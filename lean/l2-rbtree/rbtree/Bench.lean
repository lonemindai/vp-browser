import RB
import Std.Data.TreeMap
open VRB

/-! VP-L2 benchmark driver. The tree operations called here are exactly
`VRB.insert` and `VRB.find?`, the functions the theorems in RB/Proofs.lean are about. -/

/-- splitmix64, identical to the C++ driver. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- `n` keys below 2^62 (so a Lean `Nat` key stays a scalar, unboxed). -/
def genKeys (n : Nat) (seed : UInt64) (md : Nat := 0) : Array Nat := Id.run do
  let mut a := Array.mkEmpty n
  let mut s := seed
  for _ in [0:n] do
    let (z, s') := splitmix s
    s := s'
    let k := (z >>> 2).toNat
    a := a.push (if md == 0 then k else k % md)
  return a

/-- Runtime checks (not proofs): red-black shape and BST order of a built tree. -/
partial def bh : Tree α → Option Nat
  | .leaf => some 0
  | .node c l _ _ r => do
    let a ← bh l; let b ← bh r
    if a != b then none else
    if c == .red then
      (match l, r with
       | .node .red .., _ => none
       | _, .node .red .. => none
       | _, _ => some a)
    else some (a + 1)

def inorderOk : Tree α → Option Nat → Bool × Option Nat
  | .leaf, prev => (true, prev)
  | .node _ l k _ r, prev =>
    let (ok1, p1) := inorderOk l prev
    let ok2 := match p1 with | some p => p < k | none => true
    let (ok3, p3) := inorderOk r (some k)
    (ok1 && ok2 && ok3, p3)

def runVRB (keys miss : Array Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut t : Tree Nat := empty
  for i in [0:keys.size] do
    t := insert t keys[i]! i
  let t1 ← IO.monoNanosNow
  let mut sum : Nat := 0
  let mut hits : Nat := 0
  for i in [0:keys.size] do
    match find? t keys[i]! with
    | some v => sum := sum + v; hits := hits + 1
    | none => pure ()
  let t2 ← IO.monoNanosNow
  let mut mhits : Nat := 0
  for i in [0:miss.size] do
    if (find? t miss[i]!).isSome then mhits := mhits + 1
  let t3 ← IO.monoNanosNow
  let rbOk := (bh t).isSome && (match t with | .node .red .. => false | _ => true)
  let bstOk := (inorderOk t none).1
  IO.println s!"impl=lean-vrb n={keys.size} size={size t} hits={hits} sum={sum} misshits={mhits} height={height t} rb_ok={rbOk} bst_ok={bstOk} insert_ns={t1-t0} lookup_ns={t2-t1} miss_ns={t3-t2}"

def runStd (keys miss : Array Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut t : Std.TreeMap Nat Nat := {}
  for i in [0:keys.size] do
    t := t.insert keys[i]! i
  let t1 ← IO.monoNanosNow
  let mut sum : Nat := 0
  let mut hits : Nat := 0
  for i in [0:keys.size] do
    match t.get? keys[i]! with
    | some v => sum := sum + v; hits := hits + 1
    | none => pure ()
  let t2 ← IO.monoNanosNow
  let mut mhits : Nat := 0
  for i in [0:miss.size] do
    if (t.get? miss[i]!).isSome then mhits := mhits + 1
  let t3 ← IO.monoNanosNow
  IO.println s!"impl=lean-std-treemap n={keys.size} size={t.size} hits={hits} sum={sum} misshits={mhits} insert_ns={t1-t0} lookup_ns={t2-t1} miss_ns={t3-t2}"

def main (args : List String) : IO UInt32 := do
  match args with
  | impl :: nStr :: rest =>
    let n := nStr.toNat!
    let md := match rest with | [m] => m.toNat! | _ => 0
    let keys := genKeys n 42 md
    let miss := genKeys n 4242 md
    if impl == "vrb" then runVRB keys miss
    else if impl == "std" then runStd keys miss
    else IO.eprintln "impl must be vrb or std"; return 2
    return 0
  | _ => IO.eprintln "usage: rb-bench vrb|std N [key-modulus]"; return 2
