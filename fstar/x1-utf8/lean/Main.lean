import Utf8
/-! VP-X1 Lean program: calls the extracted Low* validator through FFI (`Utf8.validate?`) on every record of
the test set and checks it against (a) the Lean spec model `Utf8.Spec.valid` (GENERATED from Utf8.spec),
(b) the Lean DFA `Utf8.Model.dfaValid` (proved equal to the spec in Utf8/Theorems.lean), and (c) the
reference bit from CPython's strict UTF-8 decoder in the expected file.
Usage: utf8x1 VEC EXP. Exit 0 iff every record agrees on all four. -/
open Utf8

def rd32 (b : ByteArray) (p : Nat) : Nat :=
  b[p]!.toNat ||| (b[p+1]!.toNat <<< 8) ||| (b[p+2]!.toNat <<< 16) ||| (b[p+3]!.toNat <<< 24)

def main (args : List String) : IO UInt32 := do
  let [vec, exp] := args | IO.eprintln "usage: utf8x1 VEC EXP"; return 2
  let all ← IO.FS.readBinFile vec
  let expLines := (← IO.FS.lines exp)
  if all.size < 12 || all.extract 0 8 != "X1VEC001".toUTF8 then IO.eprintln "bad magic"; return 2
  let n := rd32 all 8
  if expLines.size != n then IO.eprintln s!"expected file has {expLines.size} lines, vectors {n}"; return 2
  let mut p := 12
  let mut catN : Array Nat := #[0, 0, 0]
  let mut catV : Array Nat := #[0, 0, 0]
  let mut agree := 0
  let mut bad := 0
  for k in [0:n] do
    let cat := all[p]!.toNat
    let len := rd32 all (p + 1)
    let rec_ := all.extract (p + 5) (p + 5 + len)
    p := p + 5 + len
    let some c := validate? rec_ | IO.eprintln s!"record {k}: too long for the C"; return 2
    let spec := Utf8.Spec.valid rec_
    let dfa := Utf8.Model.dfaValid rec_
    let ref := match (expLines[k]!.splitOn " ") with
      | [_, _, _, r] => r == "1"
      | _ => !c
    if rec_.size == len && c == spec && spec == dfa && dfa == ref then agree := agree + 1
    else
      bad := bad + 1
      if bad ≤ 10 then IO.eprintln s!"MISMATCH record {k} cat {cat} len {len}: C {c} spec {spec} dfa {dfa} ref {ref}"
    catN := catN.modify cat (· + 1)
    if c then catV := catV.modify cat (· + 1)
  if p != all.size then IO.eprintln "trailing bytes"; return 2
  IO.println s!"Lean FFI test: records {n}; edge {catN[0]!} ({catV[0]!} valid), random {catN[1]!} ({catV[1]!} valid), large {catN[2]!} ({catV[2]!} valid)"
  IO.println s!"agree (C via FFI = Lean spec model = Lean DFA = CPython strict decode): {agree} of {n}; mismatches {bad}"
  return (if bad == 0 then 0 else 1)
