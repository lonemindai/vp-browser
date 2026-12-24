#!/usr/bin/env python3
"""VP-X1 negative controls (order 20261206-producer-vp-x1). Writes edited COPIES, one directory per control,
under OUT; the delivered sources are never touched. Each control MUST be rejected by the named checker.
Usage: make_controls.py X1_DIR OUT   (writes OUT/controls.tsv: name, checker, expected, what)"""
import os, shutil, subprocess, sys

X, OUT = sys.argv[1], sys.argv[2]
os.makedirs(OUT, exist_ok=True)
rows = []

def edit(text, old, new):
    assert text.count(old) == 1, f"anchor not found exactly once: {old!r}"
    return text.replace(old, new, 1)

def fstar_control(name, what, spec_text=None, low_edit=None):
    d = os.path.join(OUT, name); os.makedirs(d, exist_ok=True)
    spec = os.path.join(d, "Utf8.spec")
    open(spec, "w").write(spec_text if spec_text is not None else open(f"{X}/spec/Utf8.spec").read())
    # the F* and Lean spec copies are always produced by the delivered generator from the control's spec
    subprocess.run([sys.executable, f"{X}/gen/gen_spec.py", spec, f"{d}/Utf8.Spec.fst", f"{d}/Spec.lean"], check=True, capture_output=True)
    low = open(f"{X}/fstar/Utf8.Low.fst").read()
    if low_edit: low = edit(low, *low_edit)
    open(f"{d}/Utf8.Low.fst", "w").write(low)
    rows.append((name, "fstar", "Error 19", what))

def lean_control(name, what, spec_text=None, thm_edit=None):
    d = os.path.join(OUT, name); os.makedirs(f"{d}/Utf8", exist_ok=True)
    spec = os.path.join(d, "Utf8.spec")
    open(spec, "w").write(spec_text if spec_text is not None else open(f"{X}/spec/Utf8.spec").read())
    subprocess.run([sys.executable, f"{X}/gen/gen_spec.py", spec, f"{d}/Utf8.Spec.fst", f"{d}/Utf8/Spec.lean"], check=True, capture_output=True)
    thm = open(f"{X}/lean/Utf8/Theorems.lean").read()
    if thm_edit: thm = edit(thm, *thm_edit)
    open(f"{d}/Utf8/Theorems.lean", "w").write(thm)
    rows.append((name, "lean", "error", what))

spec = open(f"{X}/spec/Utf8.spec").read()
E0_ROW = "(in (byte 0) 0xE0 0xE0) (in (byte 1) 0xA0 0xBF)"
spec_mut = edit(spec, E0_ROW, "(in (byte 0) 0xE0 0xE0) (in (byte 1) 0x80 0xBF)")   # admits overlong E0 80..9F

# --- F*: the Low* code is checked against the spec as generated ---
fstar_control("NC_F_STEP_E0", "Low* step after E0 accepts 80..BF (overlong 3-byte forms)",
              low_edit=("else if q = 4uy then (if in_range b 0xA0uy 0xBFuy", "else if q = 4uy then (if in_range b 0x80uy 0xBFuy"))
fstar_control("NC_F_STEP_ED", "Low* step after ED accepts 80..BF (encoded surrogates D800..DFFF)",
              low_edit=("else if q = 5uy then (if in_range b 0x80uy 0x9Fuy", "else if q = 5uy then (if in_range b 0x80uy 0xBFuy"))
fstar_control("NC_F_STEP_F4", "Low* step after F4 accepts 80..9F (code points above U+10FFFF)",
              low_edit=("else if q = 7uy then (if in_range b 0x80uy 0x8Fuy", "else if q = 7uy then (if in_range b 0x80uy 0x9Fuy"))
fstar_control("NC_F_LEAD_C1", "Low* accepts lead byte C0..C1 (overlong 2-byte forms)",
              low_edit=("else if in_range b 0xC2uy 0xDFuy then 1uy", "else if in_range b 0xC0uy 0xDFuy then 1uy"))
fstar_control("NC_F_FINAL", "validate returns true in a mid-character state (truncated input accepted)",
              low_edit=("    pop_frame ();\n    q = 0uy", "    pop_frame ();\n    U8.lte q 1uy"))
fstar_control("NC_F_OOB", "body reads buf[i+1] (past the end on the last byte)",
              low_edit=("= let b = buf.(i) in", "= let b = buf.(U32.add_mod i 1ul) in"))
fstar_control("NC_F_SPEC_MUT", "the ONE spec edited (E0 row admits 80..9F), F* spec regenerated, Low* unchanged",
              spec_text=spec_mut)
# --- Lean: the Lean theorems are checked against the spec as generated ---
lean_control("NC_L_SPEC_MUT", "the ONE spec edited (E0 row admits 80..9F), Lean spec regenerated, Theorems unchanged",
             spec_text=spec_mut)
lean_control("NC_L_DFA_E0", "Lean DFA step after E0 accepts 80..BF",
             thm_edit=("else if q = 4 then (if inr b 0xA0 0xBF", "else if q = 4 then (if inr b 0x80 0xBF"))
# --- generator check: a hand edit of a generated file, and a spec edit not regenerated ---
d = os.path.join(OUT, "NC_G_HANDEDIT"); os.makedirs(d, exist_ok=True)
shutil.copy(f"{X}/fstar/Utf8.Spec.fst", d)
open(f"{d}/Spec.lean", "w").write(edit(open(f"{X}/lean/Utf8/Spec.lean").read(), "decide ((s[i + 1]!).toNat ≤ 0x8F)", "decide ((s[i + 1]!).toNat ≤ 0x9F)"))
shutil.copy(f"{X}/spec/Utf8.spec", d)
rows.append(("NC_G_HANDEDIT", "gen-check", "DIFFERS", "generated Lean spec edited by hand (F4 row 80..9F), Utf8.spec unchanged"))
d = os.path.join(OUT, "NC_G_STALE"); os.makedirs(d, exist_ok=True)
open(f"{d}/Utf8.spec", "w").write(spec_mut)
shutil.copy(f"{X}/fstar/Utf8.Spec.fst", d); shutil.copy(f"{X}/lean/Utf8/Spec.lean", d)
rows.append(("NC_G_STALE", "gen-check", "DIFFERS", "Utf8.spec edited, generated F*/Lean copies not regenerated"))

with open(os.path.join(OUT, "controls.tsv"), "w") as f:
    f.write("name\tchecker\texpected\twhat\n")
    for r in rows: f.write("\t".join(r) + "\n")
print(f"controls written: {len(rows)}")
