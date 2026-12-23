namespace VP.Select

structure Ed where
  buf : List Char
  anchor : Nat
  focus : Nat
  deriving DecidableEq, Repr

def WF (e : Ed) : Prop := e.anchor ≤ e.buf.length ∧ e.focus ≤ e.buf.length

def lo (e : Ed) : Nat := min e.anchor e.focus
def hi (e : Ed) : Nat := max e.anchor e.focus

def selected (e : Ed) : List Char := (e.buf.drop (lo e)).take (hi e - lo e)
def collapsed (e : Ed) : Bool := e.anchor == e.focus

def extendLeft (e : Ed) : Ed := { e with focus := e.focus - 1 }
def extendRight (e : Ed) : Ed := { e with focus := min (e.focus + 1) e.buf.length }
def extendHome (e : Ed) : Ed := { e with focus := 0 }
def extendEnd (e : Ed) : Ed := { e with focus := e.buf.length }
def selectAll (e : Ed) : Ed := ⟨e.buf, 0, e.buf.length⟩

/-- Replace the selection with `s`; the caret lands after the inserted text. -/
def paste (s : List Char) (e : Ed) : Ed :=
  let k := lo e + s.length
  ⟨e.buf.take (lo e) ++ s ++ e.buf.drop (hi e), k, k⟩

/-- Cut: the clipboard gets the selection, the buffer loses it. -/
def cut (e : Ed) : List Char × Ed := (selected e, paste [] e)


theorem paste_length (s : List Char) (e : Ed) (h : WF e) :
    (paste s e).buf.length = e.buf.length - (hi e - lo e) + s.length :=
  by sorry

end VP.Select
