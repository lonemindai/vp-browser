# VP-Browser — a web browser specified in Lean 4

Release package, cut 2026-12-21 at the partner's order.

## What this is
A web browser specified component-by-component in Lean 4:
33 in-scope components (S01–S33: UTF-8, buffers, parsing,
URL, headers, cookies, redirects, chunked transfer, TLS and
TLS records, CSS cascade, selection, line-breaking, bidi,
cache, MIME, forms, focus, scroll, and more). 27 of them have
a formal spec file; the other 6 are in scope but have no spec.
There is also a validation tree of 348 proof obligations
generated from those specs.

## What is proved, exactly
In the mill run of 2026-12-16 → 2026-12-17 (order
20261216-partner-mill-vp-browser-build, Judge PASS
2026-12-17), local hardware kernel-verified **95 of the 348
obligations** (49 on Abraham, 46 on Isaac) — Einstein wrote
theorem statements only, cheap Luna/Haiku-class models
produced candidate proofs, the Lean kernel judged. The
remaining 253 obligations are open and are NOT proofs. None of
the 348 obligation files in `targets/build/validate/` contains
a proof (every one contains `sorry`), including the files for
the 95 verified obligations: the morning report records that
result, but those proofs are not in this package. Loading coverage was 27 of 33
components (81.8%) — that is components with obligations
loaded into the mill, not completed browser work.

## Contents
- `targets/SCOPE.json` — the amended scope of record
  (Producer-adopted, 2026-12-17)
- `targets/spec/` — the 27 component spec files (Lean)
- `targets/build/validate/` — the 348 obligation files
- `MORNING-REPORT-0436.md` — the run's own morning report
- `BAR2-ENUMERATION.md` — the scope denominator enumeration

## Provenance
Built by the Cadre fleet's proof mill (Qwen/Luna/Haiku
generation, dual Lean checkers on Abraham + Isaac) under
partner registers 1839–1865. Package sha256 (tarball):
c588f7582b0db277… (full hash in the release note).
