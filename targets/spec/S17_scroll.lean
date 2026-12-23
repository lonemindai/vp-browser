--@ns VP.Scroll
--@component L-SCROLL-VIEW | browser engine: viewport scrolling (clamp, page keys, scroll-into-view of the focused box)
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

--@thm scrollTo_wf
theorem scrollTo_wf (v : View) (y : Nat) : WF (scrollTo v y)
--@thm scrollTo_idem
theorem scrollTo_idem (v : View) (y : Nat) : scrollTo (scrollTo v y) y = scrollTo v y
--@thm scrollTo_inside
theorem scrollTo_inside (v : View) (y : Nat) (h : y ≤ maxY v) : (scrollTo v y).y = y
--@thm scrollDown_mono
theorem scrollDown_mono (v : View) (d : Nat) (h : WF v) : v.y ≤ (scrollDown v d).y
--@thm scrollUp_mono
theorem scrollUp_mono (v : View) (d : Nat) (h : WF v) : (scrollUp v d).y ≤ v.y
--@thm down_up
theorem down_up (v : View) (d : Nat) (h : WF v) (hd : v.y + d ≤ maxY v) : scrollUp (scrollDown v d) d = v
--@thm home_y
theorem home_y (v : View) : (home v).y = 0
--@thm endV_wf
theorem endV_wf (v : View) : WF (endV v) ∧ (endV v).y = maxY v
--@thm pageDown_wf
theorem pageDown_wf (v : View) : WF (pageDown v)
--@thm intoView_wf
theorem intoView_wf (v : View) (top h : Nat) (hv : WF v) : WF (intoView v top h)
--@thm intoView_visible
theorem intoView_visible (v : View) (top h : Nat) (hh : h ≤ v.viewH) (hd : top + h ≤ v.docH) (hv : v.viewH ≤ v.docH) :
    visible (intoView v top h) top h = true
--@thm intoView_noop
theorem intoView_noop (v : View) (top h : Nat) (hvis : visible v top h = true) : intoView v top h = v
--@test
#guard (scrollDown ⟨1000, 300, 650⟩ 100).y = 700
#guard (intoView ⟨1000, 300, 0⟩ 500 50).y = 250
#guard (intoView ⟨1000, 300, 600⟩ 100 50).y = 100
#guard (List.range 40).all (fun t => (List.range 8).all (fun h => let v : View := ⟨40, 8, 13⟩; !(decide (t + h ≤ 40)) || visible (intoView v t h) t h))
