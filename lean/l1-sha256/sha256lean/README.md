# sha256sum-lean — a pure-Lean 4 `sha256sum` (VP-L1 exercise)

**Exercise only.** Real cryptography in this programme uses HACL* (`tools/fstar/hacl`), never this code.
The program is ordinary Lean 4 (core library only: no Mathlib, no FFI, no `@[extern]`, no `implemented_by`).

## Build

Needs elan with the toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`, installed on Abraham).
```
cd sha256lean        # from the delivery folder (the ticket folder: sha256lean/, tests/, logs/)
lake build            # builds .lake/build/bin/sha256sum-lean 
```

## Run

```
.lake/build/bin/sha256sum-lean FILE...        # one line per file:  <64 lowercase hex>  <name>
.lake/build/bin/sha256sum-lean < FILE         # stdin, printed as "-"
printf abc | .lake/build/bin/sha256sum-lean -
# ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  -
.lake/build/bin/sha256sum-lean -- -oddname    # "--" ends option parsing; hashes a file named -oddname (create one first)
```
- Output format = GNU coreutils 9.4 `sha256sum` default output: hash, two spaces, file name, newline.
  Names containing `\`, newline or carriage return are escaped (`\\`, `\n`, `\r`) and the line starts with `\`, as coreutils does.  (bar1.log section (c) for `\` and newline; logs/negative_checks.txt for carriage return.)
- Missing file, unreadable (permission-denied) file or directory: message on stderr, the other files are still hashed, exit status 1 (same stdout and exit status as coreutils; stderr wording differs).
- No options are implemented (`-c/--check`, `-b`, `-t`, `--tag`, `-z` are refused with exit 1).

## Verify

Prerequisites on the host (defaults are this host's paths in `tests/run_bar1.sh`; on another host set the environment variables `VPL1_NIST_DIR` and `VPL1_EXTRA_FILES`, see below): GNU coreutils `sha256sum`, python3, the NIST CAVP SHA byte test vectors (`shabytetestvectors.zip`, from https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/shabytetestvectors.zip, unpacked so that `SHA256ShortMsg.rsp`, `SHA256LongMsg.rsp` and `SHA256Monte.rsp` sit in the `V=` directory; they are not copied into the delivery), elan with Lean 4.36.0, and three real files (on another host, set `VPL1_NIST_DIR` to the unpacked vectors and `VPL1_EXTRA_FILES` to any three existing files; the defaults are this host's paths, since each is compared against coreutils, not against a stored hash). Run as a non-root user; under root the permission-denied case is skipped and says so. The 100 MiB + 3 random test file is generated on first run under `~/.cache/vpl1-files`.

```
tests/run_all.sh     # from the delivery folder; bar 2 (clean build, axioms, controls), bar 1 (NIST + files vs coreutils), bar 3 (speed); ~1 min
```
Padding theorem: `Sha256/Padding.lean` (`pad_length_mod64`, runtime form `finalBlocks_size_mod64`); axioms via `lake env lean PadCheck.lean`.

## Layout
- `Sha256/Padding.lean` — FIPS 180-4 §5.1.1 padding and its theorems (the executable calls `finalBlocks` from this file).
- `Sha256/Core.lean` — constants, compression function, streaming hash (1 MiB reads), hex output.
- `Main.lean` — the CLI.
- `PadCheck.lean` — `#print axioms` for all 12 padding theorems; also a small exe printing padded sizes.
- `NegControl.lean`, `TamperSorry.lean` — controls that must fail (not build targets).
