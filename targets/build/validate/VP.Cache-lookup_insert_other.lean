namespace VP.Cache

/-- Most recently used first; keys are URL ids. -/
abbrev C := List (Nat × Nat)

def lookup (c : C) (k : Nat) : Option Nat := (c.find? (·.1 == k)).map (·.2)

def touch (c : C) (k : Nat) : C :=
  match c.find? (·.1 == k) with
  | some e => e :: c.filter (·.1 != k)
  | none => c

def insert (cap : Nat) (c : C) (k v : Nat) : C := ((k, v) :: c.filter (·.1 != k)).take cap

def Keys (c : C) : Prop := (c.map (·.1)).Nodup


theorem lookup_insert_other (cap : Nat) (c : C) (k j v : Nat) (hj : j ≠ k) (hl : c.length < cap) :
    lookup (insert cap c k v) j = lookup c j :=
  by sorry

end VP.Cache
