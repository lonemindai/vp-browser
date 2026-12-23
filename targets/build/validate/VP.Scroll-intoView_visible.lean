namespace VP.Scroll

structure View where
  docH : Nat
  viewH : Nat
  y : Nat
  deriving DecidableEq, Repr

def maxY (v : View) : Nat := v.docH - v.viewH
def WF (v : View) : Prop := v.y ≤ maxY v

def clampY (v : View) (y : Nat) : Nat := min y (maxY v)
def scrollTo (v : View) (y : Nat) : View := { v with y := clampY v y }
def scrollDown (v : View) (d : Nat) : View := scrollTo v (v.y + d)
def scrollUp (v : View) (d : Nat) : View := scrollTo v (v.y - d)
def pageDown (v : View) : View := scrollDown v (v.viewH - v.viewH / 8)
def home (v : View) : View := scrollTo v 0
def endV (v : View) : View := scrollTo v (maxY v)

/-- Box [top, top+h) fully visible? -/
def visible (v : View) (top h : Nat) : Bool := v.y ≤ top && top + h ≤ v.y + v.viewH

/-- Minimal scroll that brings a box into view (top-aligned if it is taller than the viewport). -/
def intoView (v : View) (top h : Nat) : View :=
  if visible v top h then v
  else if top < v.y || v.viewH < h then scrollTo v top
  else scrollTo v (top + h - v.viewH)


theorem intoView_visible (v : View) (top h : Nat) (hh : h ≤ v.viewH) (hd : top + h ≤ v.docH) (hv : v.viewH ≤ v.docH) :
    visible (intoView v top h) top h = true :=
  by sorry

end VP.Scroll
