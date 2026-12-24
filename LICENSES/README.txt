Third-party material in this release and its downloads.

- fonts/unifont-18.0.02.hex, unifont_upper-18.0.02.hex: GNU Unifont, dual licensed SIL OFL 1.1 and
  GNU GPL 2 or later with the font embedding exception. Unifont-OFL-1.1.txt, Unifont-LICENSE.txt.
- PNG images of the demo site: PngSuite, (c) Willem van Schaik. PngSuite-LICENSE.txt.
- minduka.png (the gift-box picture of the demo site): Minduka_Present_Blue_Pack.png from the sample
  data of Matplotlib. Matplotlib-LICENSE.txt.
- browser/Html/Entities.lean holds the WHATWG named character references (WHATWG-LICENSE.txt: BSD
  3-Clause when used in source code); browser/Font/CaseData.lean holds Unicode case data
  (Unicode-LICENSE.txt). Both are compiled into vpb9.
- vpb9 (the engine binary) contains the Lean 4.36.0 runtime and library (Apache-2.0) and the libraries
  Lean links in. Lean4-LICENSE.txt, Lean4-THIRD-PARTY.txt.
- vpb9 also contains GNU MP (GMP), linked in statically by the Lean toolchain. GMP is LGPL 3 or later
  or GPL 2 or later; the LGPL text and the GPL 3 it refers to are GMP-LGPL-3.txt and GMP-GPL-3.txt.
  The engine's complete source and build file are in browser/ of the source release, so it can be
  rebuilt and relinked with another GMP. GMP source: https://gmplib.org/
- third-party/hacl-star (source release only): HACL*, see the LICENSE file there and the notices in each file.
- SDL2, Xvfb, Python and Pillow are not included. You install them from your Linux distribution.
