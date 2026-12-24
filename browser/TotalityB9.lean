import Font
import Layout
import Nav
import Png
import Window
import Lean
open Lean Meta

/-! VP-B9 totality audit (the VP-B3 audit, Totality.lean, widened to the VP-B5..VP-B8 modules; VP-B6 added Nav.Inline, Nav.History, Nav.Scale, VP-B7 Nav.Focus and VP-B8 Nav.Edit and Nav.Field and VP-B9 adds Nav.Url, all under the same `Nav` prefix): every
constant defined in the modules Html.*, Css.*, Font.*, Layout.*, Nav.*, Png.* and Window is listed by
kind (compiler auxiliaries `*._unsafe_rec` and `*.ctorIdx*` are counted and skipped: they
exist for structurally recursive definitions and inductives and are not part of the kernel
terms); the audit fails (throws) if any is `unsafe`, `partial` (compiled through an opaque with an
`_unsafe_rec` implementation), an axiom, or carries `implemented_by`/`extern`. -/
#eval show MetaM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut nDefs := 0
  let mut nThms := 0
  let mut bad : Array String := #[]
  let mut nInternal := 0
  let mut wf : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    let ms := m.toString
    unless ms.startsWith "Html" || ms.startsWith "Css" || ms.startsWith "Font" || ms.startsWith "Layout" ||
      ms.startsWith "Nav" || ms.startsWith "Png" || ms == "Window" do continue
    let internal := (n.toString.splitOn "_unsafe_rec").length > 1 ||
      (n.toString.splitOn "ctorIdx").length > 1
    if internal then
      nInternal := nInternal + 1
      continue
    if ci.isUnsafe then bad := bad.push s!"unsafe {n}"
    match ci with
    | .opaqueInfo _ => bad := bad.push s!"opaque (partial?) {n}"
    | .axiomInfo _ => bad := bad.push s!"axiom {n}"
    | .defnInfo d =>
      nDefs := nDefs + 1
      if d.value.getUsedConstants.contains ``WellFounded.fix then
        wf := wf.push n.toString
    | .thmInfo _ => nThms := nThms + 1
    | _ => pure ()
    if (Compiler.getImplementedBy? env n).isSome then bad := bad.push s!"implemented_by {n}"
    if isExtern env n then bad := bad.push s!"extern {n}"
  IO.println s!"TOTALITY defs={nDefs} theorems={nThms} compiler-internal-skipped={nInternal} wf-direct={wf.size} flagged={bad.size}"
  for w in wf do IO.println s!"WF {w}"
  for b in bad do IO.println s!"FLAG {b}"
  unless bad.isEmpty do throwError "totality audit failed"
