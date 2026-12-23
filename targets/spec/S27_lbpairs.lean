--@ns VP.LbPairs
--@component L-UAX14-CLASSES | ladder alternative (UAX #14): pair rules over abstract line-break classes (class table data not included)
inductive C where
  | BK | CR | LF | SP | GL | OP | CL | QU | AL | NU | ID | ZW
  deriving DecidableEq, Repr

inductive Act where
  | must | allow | forbid
  deriving DecidableEq, Repr

/-- Pair decision between adjacent classes `a` (before) and `b` (after); `spBefore`: spaces were skipped (LB18). -/
def pair (a b : C) (spBefore : Bool) : Act :=
  if a = .BK || a = .LF || (a = .CR && b != .LF) then .must           -- LB4, LB5
  else if a = .CR && b = .LF then .forbid                              -- LB5
  else if b = .BK || b = .CR || b = .LF || b = .SP || b = .ZW then .forbid   -- LB6, LB7
  else if a = .ZW then .allow                                          -- LB8
  else if a = .GL || b = .GL then .forbid                              -- LB12, LB12a
  else if b = .CL then .forbid                                         -- LB13
  else if a = .OP then .forbid                                         -- LB14
  else if a = .QU || b = .QU then .forbid                              -- LB19
  else if spBefore then .allow                                         -- LB18
  else if (a = .AL || a = .NU) && (b = .AL || b = .NU) then .forbid    -- LB23, LB28
  else if a = .ID || b = .ID then .allow
  else .allow                                                          -- LB31

/-- Break decisions between consecutive non-space classes of a line (spaces collapsed into the flag). -/
def decisions : Bool → List C → List Act
  | _, [] => []
  | _, [_] => []
  | sp, a :: b :: rest =>
    if b = .SP then decisions true (a :: rest)
    else pair a b sp :: decisions false (b :: rest)

def breaks (cs : List C) : Nat := (decisions false cs).countP (· != .forbid)

--@thm pair_hard
theorem pair_hard (b : C) (sp : Bool) : pair .BK b sp = .must ∧ pair .LF b sp = .must
--@thm pair_crlf
theorem pair_crlf (sp : Bool) : pair .CR .LF sp = .forbid
--@thm pair_before_space
theorem pair_before_space (a : C) (sp : Bool) (ha : a ≠ .BK ∧ a ≠ .LF ∧ a ≠ .CR) : pair a .SP sp = .forbid
--@thm pair_glue
theorem pair_glue (a b : C) (sp : Bool) (ha : a = .GL ∨ b = .GL) (hb : a ≠ .BK ∧ a ≠ .LF ∧ a ≠ .CR ∧ a ≠ .ZW)
    (hb2 : b ≠ .BK ∧ b ≠ .CR ∧ b ≠ .LF ∧ b ≠ .SP ∧ b ≠ .ZW) : pair a b sp = .forbid
--@thm pair_open
theorem pair_open (b : C) (sp : Bool) (hb : b ≠ .BK ∧ b ≠ .CR ∧ b ≠ .LF ∧ b ≠ .SP ∧ b ≠ .ZW) : pair .OP b sp = .forbid
--@thm pair_alnum
theorem pair_alnum (sp : Bool) : pair .AL .NU sp = (if sp then .allow else .forbid)
--@thm pair_zw
theorem pair_zw (b : C) (sp : Bool) (hb : b ≠ .BK ∧ b ≠ .CR ∧ b ≠ .LF ∧ b ≠ .SP ∧ b ≠ .ZW) : pair .ZW b sp = .allow
--@thm decisions_length
theorem decisions_length (sp : Bool) (cs : List C) (h : C.SP ∉ cs) : (decisions sp cs).length = cs.length - 1
--@thm breaks_le
theorem breaks_le (cs : List C) : breaks cs ≤ cs.length
--@thm breaks_word
theorem breaks_word (n : Nat) : breaks (List.replicate n .AL) = 0
--@test
#guard decisions false [.AL, .SP, .AL] = [.allow]
#guard decisions false [.AL, .AL] = [.forbid]
#guard decisions false [.OP, .SP, .AL] = [.forbid]
#guard decisions false [.AL, .GL, .AL] = [.forbid, .forbid]
#guard breaks [.ID, .ID, .ID] = 2
