namespace VP.LbPairs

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


theorem pair_glue (a b : C) (sp : Bool) (ha : a = .GL ∨ b = .GL) (hb : a ≠ .BK ∧ a ≠ .LF ∧ a ≠ .CR ∧ a ≠ .ZW)
    (hb2 : b ≠ .BK ∧ b ≠ .CR ∧ b ≠ .LF ∧ b ≠ .SP ∧ b ≠ .ZW) : pair a b sp = .forbid :=

 by
  by_cases h1 : a = .GL
  all_goals simp_all [pair, DecidableEq]
  <;> simp_all [ha, hb]
  <;> simp_all [DecidableEq]
  <;> omega

end VP.LbPairs
