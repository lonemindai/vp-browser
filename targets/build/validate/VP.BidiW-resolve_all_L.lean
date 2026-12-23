namespace VP.BidiW

inductive B where
  | L | R | AL | EN | AN | ES | ET | CS | NSM | ON
  deriving DecidableEq, Repr

/-- W1 (simplified, sos given): NSM takes the type of the previous character (or sos). -/
def w1 (prev : B) : List B → List B
  | [] => []
  | x :: xs => let y := if x = .NSM then prev else x; y :: w1 y xs

/-- W2: EN preceded (through any chars) by AL becomes AN; `strong` is the last strong type seen. -/
def w2 (strong : B) : List B → List B
  | [] => []
  | x :: xs =>
    let s' := if x = .L || x = .R || x = .AL then x else strong
    (if x = .EN && strong = .AL then .AN else x) :: w2 s' xs

/-- W3: AL becomes R. -/
def w3 (xs : List B) : List B := xs.map (fun x => if x = .AL then .R else x)

/-- W7: EN preceded by strong L (or sos L) becomes L. -/
def w7 (strong : B) : List B → List B
  | [] => []
  | x :: xs =>
    let s' := if x = .L || x = .R then x else strong
    (if x = .EN && strong = .L then .L else x) :: w7 s' xs

/-- I1-I2: implicit level of a resolved type at embedding level e. -/
def implicit (e : Nat) (x : B) : Nat :=
  if e % 2 = 0 then (if x = .R then e + 1 else if x = .AN || x = .EN then e + 2 else e)
  else (if x = .L || x = .EN || x = .AN then e + 1 else e)

def resolve (sos : B) (e : Nat) (xs : List B) : List Nat :=
  (w7 sos (w3 (w2 sos (w1 sos xs)))).map (implicit e)


theorem resolve_all_L (e : Nat) (n : Nat) (h : e % 2 = 0) : resolve .L e (List.replicate n .L) = List.replicate n e :=
  by sorry

end VP.BidiW
