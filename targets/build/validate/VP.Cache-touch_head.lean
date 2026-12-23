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


theorem touch_head (c : C) (k v : Nat) (h : lookup c k = some v) : (touch c k).head? = some (k, v) :=
  by sorry

end VP.Cache
