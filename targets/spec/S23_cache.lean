--@ns VP.Cache
--@component S-CACHE-LRU | substrate/state: resource cache (decoded images and pages), LRU with a capacity bound
/-- Most recently used first; keys are URL ids. -/
abbrev C := List (Nat × Nat)

def lookup (c : C) (k : Nat) : Option Nat := (c.find? (·.1 == k)).map (·.2)

def touch (c : C) (k : Nat) : C :=
  match c.find? (·.1 == k) with
  | some e => e :: c.filter (·.1 != k)
  | none => c

def insert (cap : Nat) (c : C) (k v : Nat) : C := ((k, v) :: c.filter (·.1 != k)).take cap

def Keys (c : C) : Prop := (c.map (·.1)).Nodup

--@thm lookup_insert
theorem lookup_insert (cap : Nat) (c : C) (k v : Nat) (hc : 0 < cap) : lookup (insert cap c k v) k = some v
--@thm insert_cap
theorem insert_cap (cap : Nat) (c : C) (k v : Nat) : (insert cap c k v).length ≤ cap
--@thm insert_keys
theorem insert_keys (cap : Nat) (c : C) (k v : Nat) (h : Keys c) : Keys (insert cap c k v)
--@thm lookup_insert_other
theorem lookup_insert_other (cap : Nat) (c : C) (k j v : Nat) (hj : j ≠ k) (hl : c.length < cap) :
    lookup (insert cap c k v) j = lookup c j
--@thm touch_length
theorem touch_length (c : C) (k : Nat) (h : Keys c) : (touch c k).length = c.length
--@thm touch_lookup
theorem touch_lookup (c : C) (k j : Nat) (h : Keys c) : lookup (touch c k) j = lookup c j
--@thm touch_head
theorem touch_head (c : C) (k v : Nat) (h : lookup c k = some v) : (touch c k).head? = some (k, v)
--@thm touch_keys
theorem touch_keys (c : C) (k : Nat) (h : Keys c) : Keys (touch c k)
--@thm touch_idem
theorem touch_idem (c : C) (k : Nat) (h : Keys c) : touch (touch c k) k = touch c k
--@thm insert_evicts_last
theorem insert_evicts_last (cap : Nat) (c : C) (k v : Nat) (hk : lookup c k = none) (hl : c.length = cap) (hc : 0 < cap) :
    insert cap c k v = (k, v) :: c.dropLast
--@test
#guard lookup (insert 2 (insert 2 (insert 2 [] 1 10) 2 20) 3 30) 1 = none
#guard lookup (insert 2 (insert 2 (insert 2 [] 1 10) 2 20) 3 30) 2 = some 20
#guard touch [(1, 10), (2, 20), (3, 30)] 3 = [(3, 30), (1, 10), (2, 20)]
#guard insert 3 [(1, 10), (2, 20), (3, 30)] 4 40 = [(4, 40), (1, 10), (2, 20)]
