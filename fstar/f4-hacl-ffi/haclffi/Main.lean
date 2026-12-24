import Hacl
import Sha256
/-! VP-F4 driver. Modes:
  nist <dir>        SHA256ShortMsg/LongMsg/Monte.rsp through Hacl.sha256?
  rfc <file>        RFC 8439 AEAD vectors (evidence/rfc8439_vectors.txt) + tamper rejections
  cross <list> <ffiOut> <l1Out>   hash each listed file with HACL* (FFI) and VP-L1 pure Lean,
                    writing sha256sum-format lines to the two outputs -/

def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55).toUInt8 else none

def unhex (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexVal cs[2*i]!, hexVal cs[2*i+1]! with
    | some a, some b => out := out.push (a * 16 + b)
    | _, _ => return none
  return some out

def hexOf (b : ByteArray) : String := Id.run do
  let d := "0123456789abcdef".toList.toArray
  let mut s := ""
  for x in b.toList do
    s := (s.push d[(x >>> 4).toNat]!).push d[(x &&& 15).toNat]!
  return s

def field (line key : String) : Option String :=
  let pre := key ++ " = "
  if line.startsWith pre then some ((line.drop pre.length).toString.trimAscii.toString) else none

def sha (m : ByteArray) : ByteArray := (Hacl.sha256? m).getD ByteArray.empty

/-- Short/Long message files: Len (bits), Msg, MD. Len = 0 has Msg = 00 and means the empty message. -/
def runMsgFile (path : String) : IO (Nat × Nat) := do
  let lines := (← IO.FS.lines path)
  let mut len : Nat := 0
  let mut msg : ByteArray := .empty
  let mut pass := 0
  let mut fail := 0
  for l in lines do
    let l := l.trimAscii.toString
    if let some v := field l "Len" then len := v.toNat!
    if let some v := field l "Msg" then msg := ((unhex v).getD .empty).extract 0 (len / 8)
    if let some v := field l "MD" then
      if hexOf (sha msg) == v then pass := pass + 1
      else fail := fail + 1; IO.println s!"FAIL {path} Len={len}"
  IO.println s!"{path}: pass {pass} fail {fail}"
  return (pass, fail)

/-- Monte Carlo test (SHAVS 6.4): 100 checkpoints of 1000 chained hashes each. -/
def runMonte (path : String) : IO (Nat × Nat) := do
  let lines := (← IO.FS.lines path)
  let mut seed : ByteArray := .empty
  let mut pass := 0
  let mut fail := 0
  for l in lines do
    let l := l.trimAscii.toString
    if let some v := field l "Seed" then seed := (unhex v).getD .empty
    if let some v := field l "MD" then
      let mut md0 := seed
      let mut md1 := seed
      let mut md2 := seed
      for _ in [0:1000] do
        let mi := md0 ++ md1 ++ md2
        md0 := md1; md1 := md2; md2 := sha mi
      seed := md2
      if hexOf md2 == v then pass := pass + 1 else fail := fail + 1
  IO.println s!"{path}: pass {pass} fail {fail} (Monte checkpoints)"
  return (pass, fail)

structure Vec where
  name : String
  key : ByteArray := .empty
  nonce : ByteArray := .empty
  aad : ByteArray := .empty
  pt : ByteArray := .empty
  ct : ByteArray := .empty
  tag : ByteArray := .empty

def flipBit (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b.get! i ^^^ 1)

def runRfc (path : String) : IO (Nat × Nat) := do
  let mut vs : Array Vec := #[]
  let mut cur : Option Vec := none
  for l in (← IO.FS.lines path) do
    match l.splitOn " " with
    | ["vector", n] => if let some v := cur then vs := vs.push v
                       cur := some { name := n }
    | [k, h] =>
      let b := (unhex h).getD .empty
      cur := cur.map fun v => match k with
        | "key" => { v with key := b } | "nonce" => { v with nonce := b } | "aad" => { v with aad := b }
        | "pt" => { v with pt := b } | "ct" => { v with ct := b } | "tag" => { v with tag := b } | _ => v
    | _ => if let some v := cur then vs := vs.push v; cur := none
  let cnt ← IO.mkRef ((0, 0) : Nat × Nat)
  let check (ok : Bool) (what : String) : IO Unit := do
    IO.println s!"{if ok then "PASS" else "FAIL"} {what}"
    cnt.modify fun (p, f) => if ok then (p + 1, f) else (p, f + 1)
  for v in (vs : Array Vec) do
    match Hacl.seal? v.key v.nonce v.aad v.pt with
    | some (c, t) =>
      check (c == v.ct) s!"{v.name} encrypt: ciphertext = RFC ({c.size} B)"
      check (t == v.tag) s!"{v.name} encrypt: tag = RFC {hexOf t}"
    | none => check false s!"{v.name} encrypt refused"
    check (Hacl.open? v.key v.nonce v.aad v.ct v.tag == some v.pt) s!"{v.name} decrypt: plaintext = RFC, tag accepted"
    for i in [0, 7, 15] do
      check (Hacl.open? v.key v.nonce v.aad v.ct (flipBit v.tag i) == none) s!"{v.name} decrypt: tag bit flipped in byte {i} -> rejected"
    check (Hacl.open? v.key v.nonce v.aad (flipBit v.ct 0) v.tag == none) s!"{v.name} decrypt: ciphertext byte 0 flipped -> rejected"
    check (Hacl.open? v.key v.nonce (flipBit v.aad 0) v.ct v.tag == none) s!"{v.name} decrypt: AAD byte 0 flipped -> rejected"
    check (Hacl.open? v.key (flipBit v.nonce 11) v.aad v.ct v.tag == none) s!"{v.name} decrypt: nonce byte 11 flipped -> rejected"
    check (Hacl.open? (flipBit v.key 0) v.nonce v.aad v.ct v.tag == none) s!"{v.name} decrypt: key byte 0 flipped -> rejected"
    check (Hacl.open? v.key v.nonce v.aad (v.ct.extract 0 (v.ct.size - 1)) v.tag == none) s!"{v.name} decrypt: truncated ciphertext -> rejected"
    check (Hacl.seal? (v.key.extract 0 31) v.nonce v.aad v.pt == none) s!"{v.name} 31-byte key refused by wrapper"
  let (pass, fail) ← cnt.get
  IO.println s!"RFC 8439 vectors read: {vs.size}; checks pass {pass} fail {fail}"
  return (pass, fail)

def runCross (list ffiOut l1Out : String) : IO (Nat × Nat) := do
  let files := (← IO.FS.lines list).filter (· ≠ "")
  let hf ← IO.FS.Handle.mk ffiOut .write
  let hl ← IO.FS.Handle.mk l1Out .write
  let mut same := 0
  let mut diff := 0
  for f in files do
    let b ← IO.FS.readBinFile f
    let a := hexOf (sha b)
    let l := (Sha256.hashBytes b).hex
    hf.putStrLn s!"{a}  {f}"; hl.putStrLn s!"{l}  {f}"
    if a == l then same := same + 1 else diff := diff + 1; IO.println s!"DIFF {f}"
  IO.println s!"cross: files {files.size} ffi=vp-l1 {same} differ {diff}"
  return (same, diff)

def main (args : List String) : IO UInt32 := do
  let (p, f) ← match args with
    | ["nist", d] =>
      let a ← runMsgFile s!"{d}/SHA256ShortMsg.rsp"
      let b ← runMsgFile s!"{d}/SHA256LongMsg.rsp"
      let c ← runMonte s!"{d}/SHA256Monte.rsp"
      pure (a.1 + b.1 + c.1, a.2 + b.2 + c.2)
    | ["rfc", file] => runRfc file
    | ["cross", l, o1, o2] => runCross l o1 o2
    | _ => IO.eprintln "usage: haclffi nist DIR | rfc FILE | cross LIST FFI_OUT L1_OUT"; pure (0, 1)
  IO.println s!"TOTAL pass {p} fail {f}"
  return (if f == 0 ∧ p > 0 then 0 else 1)
