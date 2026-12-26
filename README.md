![VP-Browser: a web browser, 98% Lean](docs/screenshots/hero.png)

# VP-Browser

A real browser — HTML, CSS, layout, PNG images, links, forms — written in Lean 4, with machine-checked proofs about what it does.

**98% Lean · 155 theorems · 7,900 lines of Lean · one 7.9 MB binary**

**[Download for Windows](https://github.com/lonemindai/vp-browser/releases/download/v0.2/VP-Browser-v0.2-windows.zip) · [Download for Linux](https://github.com/lonemindai/vp-browser/releases/download/v0.2/VP-Browser-v0.2-linux-x86_64.tar.gz) · [All releases](https://github.com/lonemindai/vp-browser/releases)**

![VP-Browser tour](docs/screenshots/tour.gif)

Release v0.2. It holds the source of the browser in this release, and two downloads you can run. NOT-INCLUDED.md lists what was built and left out.

VP-Browser is a research project in verified programming: write real programs, and have a proof checker verify stated properties of them. The browser shows simple local pages. It is not a replacement for an everyday browser.

## Download and run

- **Windows:** [VP-Browser-v0.2-windows.zip](https://github.com/lonemindai/vp-browser/releases/download/v0.2/VP-Browser-v0.2-windows.zip)
- **Linux:** [VP-Browser-v0.2-linux-x86_64.tar.gz](https://github.com/lonemindai/vp-browser/releases/download/v0.2/VP-Browser-v0.2-linux-x86_64.tar.gz)
- All releases, with checksums: [the releases page](https://github.com/lonemindai/vp-browser/releases)


| File on the release page | What it is | What you need first |
|---|---|---|
| `VP-Browser-v0.2-windows.zip` | A Windows window (`VPBrowser.exe`) around the Linux browser engine, which runs inside WSL. **It is not a native Windows port.** | Windows 10 or 11 (64-bit), WSL with Ubuntu or Debian, and a few packages in it (below) |
| `VP-Browser-v0.2-linux-x86_64.tar.gz` | The same engine, opening its own window on a Linux desktop | 64-bit x86 Linux and SDL2: `sudo apt install libsdl2-2.0-0` |

**Windows.** If you have no WSL yet, run `wsl --install` in PowerShell and restart. Then, inside WSL:

    sudo apt update
    sudo apt install python3 python3-pil xvfb xauth libsdl2-2.0-0 libxtst6 ca-certificates

Unpack the whole zip and double-click `VPBrowser.exe`. If a package is missing, the window names it. The program is not signed, so Windows SmartScreen may warn about an unknown publisher; you can check the files against `SHA256SUMS`.

**Linux.** Unpack, then `./run.sh`, or `./run.sh page.html` for a page of your own.

## What the browser does

- Reads HTML and a subset of CSS, lays the page out in an 800×600 window, and draws text (GNU Unifont) and PNG images.
- Scrolls, follows links by mouse or keyboard, goes back and forward, and shows keyboard focus.
- Has text fields: typing, Backspace, Delete, Left, Right, Home, End, and click to place the cursor.
- Submits forms with method GET to another local page, and restores what you typed when you go back.

What it does not do:

- The engine has no network code. It opens local files. The Windows program fetches one live page, the lonemind.ai homepage, over HTTPS with Python when it starts; links on that page do not open.
- No JavaScript, and no images other than PNG.
- Lists, tables, buttons, drop-down menus, text areas, `<canvas>` and some other elements are not supported. They are dropped with everything in them.
- POST forms and links to web addresses are logged, not followed.
- In the Windows program, typed characters are limited to those on a US keyboard.

## Screenshots

A page built to push the browser to its limits — the LoneMind showcase, rendered by VP-Browser itself (the page ships in `demo/showcase/` and lives on lonemind.ai):

![The LoneMind showcase page in VP-Browser](docs/screenshots/showcase-framed.png)

The start page the browser opens with:

![VP-Browser start page](docs/screenshots/start-framed.png)

Its own PNG decoder rendering the PngSuite test images:

![PngSuite page rendered by VP-Browser](docs/screenshots/pngsuite.png)

Text fields and forms:

![A form page in VP-Browser](docs/screenshots/forms.png)

CSS colours and borders:

![Colour blocks in VP-Browser](docs/screenshots/colors.png)

## What it is made of

| Part | Language | In the running browser? | Folder |
|---|---|---|---|
| Browser engine: HTML, CSS, fonts, layout, PNG decoder, navigation, forms, window loop | Lean 4 (about 7,900 lines) | yes | `browser/` |
| Window shim: the only C written for the engine | C, 143 lines, calling SDL2 | yes | `browser/shim/vpshim.c` |
| Windows shell and the bridge to WSL | C# and Python | yes, Windows download only | `packaging/`; the first version, tied to one machine, is in `windows/as-built/` |
| Binary search and merge sort (F1) | F* | no | `fstar/f1-search-sort/` |
| Ring buffer and TLV parser (F2) | Low*, with the generated C | no | `fstar/f2-ringbuf-tlv/` |
| CRC-32 (F3) | Low*, with the generated C, and a Lean version | no | `fstar/f3-crc32/` |
| SHA-256 and ChaCha20-Poly1305 called from Lean (F4) | Lean and a C shim (`hacl_shim.c`), calling HACL* | no | `fstar/f4-hacl-ffi/`, `third-party/hacl-star/` |
| UTF-8 validator called from Lean (X1) | Low*, with the generated C, and a C shim (`utf8_shim.c`) | no | `fstar/x1-utf8/` |
| SHA-256 file checksum tool (L1) | Lean 4 | no | `lean/l1-sha256/` |
| Red-black tree (L2) | Lean 4 | no | `lean/l2-rbtree/` |
| PNG decoder and encoder (L3) | Lean 4 | the decoder is, as a copy in `browser/Png/` | `lean/l3-png/` |
| HTTP/1.1 message parser and printer (L4) | Lean 4 | no | `lean/l4-http/` |

So the running browser is Lean plus a small C shim. The F*/Low* and HACL* parts are finished components that are **not yet connected** to it.

## What is proved, and what is not

**Browser engine.** `browser/Axioms.lean` lists 155 theorems. All pass the Lean kernel, using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`. Among them:

- Encoding any text for a form URL and decoding it gives the text back, and a whole query decodes to exactly the submitted pairs.
- Typing a character, then Left, then Delete leaves the field as it was.
- Back and Forward return a page with the field contents it was left with.
- Every rectangle and image block handed to the C shim lies inside the window and inside its pixel buffer.

These theorems do not say that a page looks right. That was measured, by comparing 246 rendered cases byte for byte with an independent renderer. Nothing is proved about the C shim, SDL2, the Lean compiler and runtime, the bridge, or the Windows shell.

**Separate components.**

| Part | Proved | Not proved |
|---|---|---|
| F1 | search and sort are correct and always finish | running time |
| F2 | memory safety and correct results, if the caller meets the stated conditions | that the TLV parse loop finishes |
| F3 | the Low* code computes the CRC-32 definition and is memory safe | the generated C, which was tested against zlib |
| F4 | nothing about HACL* in Lean; HACL* carries its own proofs, which were not re-run here | the C shim |
| X1 | the Low* validator accepts exactly valid UTF-8 and is memory safe | the C shim |
| L1 | 12 facts about the padding step | that the hash is correct (tested on NIST's vectors) |
| L2 | insert, lookup, the red-black shape and the height bound | running time; there is no delete |
| L3 | decoding an encoded RGBA image gives the image back, within the size limits | that every valid PNG decodes correctly (tested on PngSuite) |
| L4 | parsing a printed message gives the message back | that the parser matches the HTTP standard; on 145 reference cases it agrees on 114 |

**Specifications for a larger browser (from v0.1).** 33 components are in scope, and **27 of the 33 have a specification file**. From those come 348 proof obligations, of which **95 are proved** (27.3%) and 253 are open. The obligation files in `targets/build/validate/` are statements and every one contains `sorry`. v0.1 did not contain the 95 proofs; this release adds them in `spec-proofs/`. These specifications describe planned parts. They are not proofs about the browser you can run.

## Contents

- `browser/`: the engine. Building it gives the exact file in the downloads (below).
- `fstar/`, `lean/`, `third-party/`: the separate components and the HACL* files they use.
- `demo/`: the demo site and the form pages that the downloads open.
- `packaging/`, `windows/as-built/`: how the downloads are put together, and the original Windows shell.
- `targets/`, `MORNING-REPORT-0436.md`, `BAR2-ENUMERATION.md`, `README-v0.1.md`: the content of v0.1, unchanged; only its README has a new name. The tag `v0.1` still points to the original release.
- `spec-proofs/`: the 95 proofs.
- `MANIFEST.tsv`: every file with its origin, size and SHA-256. `NOT-INCLUDED.md`: what was left out, and why.
- `LICENSES/`: licences of the third-party material.

## Building the engine

You need Lean 4.36.0 (through `elan`), gcc, and the SDL2 2.30.0 headers and library. `browser/lakefile.lean` is shipped as it was used, so it names the SDL2 header folder of the build machine: change `sdlInc` to yours (often `/usr/include`), and the library path near it if yours differs. Then:

    cd browser
    lake build vpb9
    lake build Html Css Font Layout Shim Png Nav && lake env lean Axioms.lean
    VPB3_FONT_DIR=$PWD/fonts .lake/build/bin/vpb9 run ../demo/site/index.html

The engine in both downloads has SHA-256 `2cb316f88164c3c7228773fd53827ffe993f4a6b06eafcb8fc8ab1b983fe7cab`. On the build machine this source tree produces exactly that file. Another machine, compiler or SDL2 version may give different bytes.

The F*/Low* folders were checked with pinned versions of F*, Z3 and KaRaMeL. Their `run_all.sh` scripts name the versions and expect the original machine's folders, so they need adjusting too.

## Notes

- Source files are published as they were built, except that four browser files were reassembled and are not shown to be identical to the built originals. Some comments and scripts contain folder names, order numbers and machine names from the build environment.
- The files in this repository written for this project carry no licence yet. Third-party material keeps its own licence; see `LICENSES/README.txt`.
