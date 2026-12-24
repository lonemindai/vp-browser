/-
  Bar 1 closure listing: every constant reachable from `Png.decode` and `Png.encode` (VP-L3 F1: encoder added) through definition
  bodies (theorems are not entered: proofs are erased by the compiler). For each constant:
  module, kind, and flags @[extern], implemented_by, unsafe, partial (= opaque with an
  implemented_by `_unsafe_rec`), and whether it is `sorryAx`.
  Run: lake env lean Png/Closure.lean
-/
import Png
import Lean
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`Png.decode, `Png.encode]
  let mut out : Array (Name × String × String × List String) := #[]
  let mut parent : NameMap Name := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let modName := match env.getModuleIdxFor? n with
      | some i => (env.header.moduleNames[i.toNat]?).getD `unknown
      | none => env.mainModule
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
      | .recInfo _ => "recursor" | .quotInfo _ => "quot"
    let mut flags : List String := []
    if isExtern env n then flags := flags ++ ["extern"]
    if (Compiler.getImplementedBy? env n).isSome then flags := flags ++ ["implemented_by"]
    if ci.isUnsafe then flags := flags ++ ["unsafe"]
    if (match ci with | .opaqueInfo _ => true | _ => false) && (Compiler.getImplementedBy? env n).isSome then
      flags := flags ++ ["partial"]
    if n == ``sorryAx then flags := flags ++ ["SORRY"]
    out := out.push (n, modName.toString, kind, flags)
    match ci with
    | .defnInfo d => for c in d.value.getUsedConstants do
        if !seen.contains c && !parent.contains c then parent := parent.insert c n
        todo := todo.push c
    | .opaqueInfo d => for c in d.value.getUsedConstants do
        if !seen.contains c && !parent.contains c then parent := parent.insert c n
        todo := todo.push c
    | _ => pure ()
  let png := out.filter (fun (n, _, _, _) => (`Png).isPrefixOf n)
  let other := out.filter (fun (n, _, _, _) => !(`Png).isPrefixOf n)
  logInfo m!"CLOSURE of Png.decode + Png.encode: {out.size} constants; Png.* {png.size}; outside Png {other.size}"
  let pngFlag := png.filter (fun (_, _, _, f) => !f.isEmpty)
  logInfo m!"Png.* constants with any flag (extern/implemented_by/unsafe/partial/sorry): {pngFlag.size}"
  for (n, m, k, f) in pngFlag do logInfo m!"  FLAG {n} {m} {k} {f}"
  let sorted := png.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, m, k, _) in sorted do logInfo m!"PNG {n} [{m}] {k}"
  let otherFlag := (other.filter (fun (_, _, _, f) => !f.isEmpty)).qsort (fun a b => a.1.toString < b.1.toString)
  logInfo m!"outside Png with flags (Lean core runtime primitives, trusted): {otherFlag.size}"
  for (n, m, k, f) in otherFlag do logInfo m!"CORE-FLAG {n} [{m}] {k} {f}"
  let otherSorted := other.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, m, k, f) in otherSorted do logInfo m!"CORE {n} [{m}] {k} {f}"
  for target in [``panicCore, ``WellFounded.fix, ``sorryAx] do
    logInfo m!"REACHED {target}: {seen.contains target}"
  for target in [``panicCore, ``WellFounded.fix, ``WellFounded.Nat.fix] do
    let mut path : List Name := [target]
    let mut cur := target
    for _ in [0:60] do
      match parent.find? cur with
      | some p => path := p :: path; cur := p
      | none => break
    logInfo m!"PATH-TO {target}: {String.intercalate " > " (path.map toString)}"
  let mods := other.foldl (fun (s : Std.HashMap String Nat) (_, m, _, _) => s.insert m (s.getD m 0 + 1)) {}
  for (m, c) in mods.toList.toArray.qsort (fun a b => a.1 < b.1) do logInfo m!"MODULE {m} {c}"
