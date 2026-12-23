--@ns VP.BidiW
--@component L-BIDI-RESOLVE | ladder alternative (bidi): UAX #9 weak-type rules W1-W7 and implicit levels I1-I2 over abstract classes (class table data not included)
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

--@thm w1_length
theorem w1_length (p : B) (xs : List B) : (w1 p xs).length = xs.length
--@thm w1_no_nsm
theorem w1_no_nsm (p : B) (xs : List B) (hp : p ≠ .NSM) : B.NSM ∉ w1 p xs
--@thm w1_id
theorem w1_id (p : B) (xs : List B) (h : B.NSM ∉ xs) : w1 p xs = xs
--@thm w2_length
theorem w2_length (s : B) (xs : List B) : (w2 s xs).length = xs.length
--@thm w2_no_al_id
theorem w2_no_al_id (s : B) (xs : List B) (hs : s ≠ .AL) (h : B.AL ∉ xs) : w2 s xs = xs
--@thm w3_no_al
theorem w3_no_al (xs : List B) : B.AL ∉ w3 xs
--@thm w3_idem
theorem w3_idem (xs : List B) : w3 (w3 xs) = w3 xs
--@thm w7_length
theorem w7_length (s : B) (xs : List B) : (w7 s xs).length = xs.length
--@thm implicit_ge
theorem implicit_ge (e : Nat) (x : B) : e ≤ implicit e x ∧ implicit e x ≤ e + 2
--@thm implicit_L_even
theorem implicit_L_even (e : Nat) (h : e % 2 = 0) : implicit e .L = e
--@thm implicit_R_parity
theorem implicit_R_parity (e : Nat) : implicit e .R % 2 = 1
--@thm resolve_length
theorem resolve_length (sos : B) (e : Nat) (xs : List B) : (resolve sos e xs).length = xs.length
--@thm resolve_all_L
theorem resolve_all_L (e : Nat) (n : Nat) (h : e % 2 = 0) : resolve .L e (List.replicate n .L) = List.replicate n e
--@test
#guard w1 .L [.R, .NSM, .L, .NSM] = [.R, .R, .L, .L]
#guard w2 .L [.AL, .EN, .L, .EN] = [.AL, .AN, .L, .EN]
#guard resolve .L 0 [.L, .EN, .R, .AL, .EN] = [0, 0, 1, 1, 2]
#guard resolve .R 1 [.R, .EN, .L] = [1, 2, 2]
