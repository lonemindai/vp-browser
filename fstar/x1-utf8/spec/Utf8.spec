; VP-X1 ONE SPEC (order 20261206-producer-vp-x1). This file is the only hand-written statement of the spec.
; x1/gen/gen_spec.py translates it, syntax for syntax, into x1/fstar/Utf8.Spec.fst (checked by F*) and
; x1/lean/Utf8/Spec.lean (checked by Lean). Neither generated file is edited by hand; run_all.sh regenerates
; both and requires byte-identity with the delivered copies.
;
; What it states: "the bytes s[i..] form well-formed UTF-8", read straight off the Unicode Standard,
; Table 3-7 "Well-Formed UTF-8 Byte Sequences" (Unicode 16.0, chapter 3, section 3.9, D92):
; a byte sequence is well-formed iff it is empty, or it starts with one of the nine rows below and
; the rest after that row is well-formed.
;
;   row  code points          byte 1   byte 2   byte 3   byte 4
;   1    U+0000..U+007F       00..7F
;   2    U+0080..U+07FF       C2..DF   80..BF
;   3    U+0800..U+0FFF       E0       A0..BF   80..BF
;   4    U+1000..U+CFFF       E1..EC   80..BF   80..BF
;   5    U+D000..U+D7FF       ED       80..9F   80..BF
;   6    U+E000..U+FFFF       EE..EF   80..BF   80..BF
;   7    U+10000..U+3FFFF     F0       90..BF   80..BF   80..BF
;   8    U+40000..U+FFFFF     F1..F3   80..BF   80..BF   80..BF
;   9    U+100000..U+10FFFF   F4       80..8F   80..BF   80..BF
;
; Language (the whole of it; gen_spec.py rejects anything else):
;   (end)          no bytes left:  len(s) <= i
;   (avail k)      at least k bytes left: i + k <= len(s)
;   (byte k)       the byte s[i+k] as a natural number (only under an (avail k+1) to its left)
;   (in e lo hi)   lo <= e && e <= hi
;   (rec k)        the spec itself at i + k (k >= 1, only under an (avail k) to its left)
;   (and ...) (or ...) (if c t e) true false, integer literals (decimal or 0x hex)

(spec valid_from
  (if (end)
      true
      (or
        (and (avail 1) (in (byte 0) 0x00 0x7F)                                                              (rec 1))
        (and (avail 2) (in (byte 0) 0xC2 0xDF) (in (byte 1) 0x80 0xBF)                                      (rec 2))
        (and (avail 3) (in (byte 0) 0xE0 0xE0) (in (byte 1) 0xA0 0xBF) (in (byte 2) 0x80 0xBF)              (rec 3))
        (and (avail 3) (in (byte 0) 0xE1 0xEC) (in (byte 1) 0x80 0xBF) (in (byte 2) 0x80 0xBF)              (rec 3))
        (and (avail 3) (in (byte 0) 0xED 0xED) (in (byte 1) 0x80 0x9F) (in (byte 2) 0x80 0xBF)              (rec 3))
        (and (avail 3) (in (byte 0) 0xEE 0xEF) (in (byte 1) 0x80 0xBF) (in (byte 2) 0x80 0xBF)              (rec 3))
        (and (avail 4) (in (byte 0) 0xF0 0xF0) (in (byte 1) 0x90 0xBF) (in (byte 2) 0x80 0xBF) (in (byte 3) 0x80 0xBF) (rec 4))
        (and (avail 4) (in (byte 0) 0xF1 0xF3) (in (byte 1) 0x80 0xBF) (in (byte 2) 0x80 0xBF) (in (byte 3) 0x80 0xBF) (rec 4))
        (and (avail 4) (in (byte 0) 0xF4 0xF4) (in (byte 1) 0x80 0x8F) (in (byte 2) 0x80 0xBF) (in (byte 3) 0x80 0xBF) (rec 4)))))

; The component's contract, on both sides: validate(buf, len) = valid_from(contents of buf, 0).
