import Std.Data.HashMap
import Font.CaseData

/-!
# VP-B3: Unicode case mapping for `text-transform`

Full (one-to-many) case mappings from the generated tables in `Font.CaseData` (Unicode 15.0,
UnicodeData + unconditional SpecialCasing; no language-specific rules). A code point with no
entry maps to itself.
-/

namespace Font

def hexNat (s : String) : Option Nat :=
  s.toList.foldl (fun acc c => acc.bind fun v =>
    if '0' ≤ c && c ≤ '9' then some (v * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (v * 16 + (c.toNat - 87))
    else none) (if s.isEmpty then none else some 0)

def parseCase (t : String) : Std.HashMap Nat (List Char) :=
  (t.splitOn ";").foldl (fun m e =>
    match e.splitOn ">" with
    | [k, v] => match hexNat k with
      | some kc => m.insert kc ((v.splitOn ",").filterMap (fun x => (hexNat x).map Char.ofNat))
      | none => m
    | _ => m) {}

def upperMap : Std.HashMap Nat (List Char) := parseCase CaseData.upper
def lowerMap : Std.HashMap Nat (List Char) := parseCase CaseData.lower
def titleMap : Std.HashMap Nat (List Char) := parseCase CaseData.title

def mapWith (m : Std.HashMap Nat (List Char)) (c : Char) : List Char :=
  (m.get? c.toNat).getD [c]

def toUpperFull (cs : List Char) : List Char := cs.flatMap (mapWith upperMap)
def toLowerFull (cs : List Char) : List Char := cs.flatMap (mapWith lowerMap)
def toTitle (c : Char) : List Char := mapWith titleMap c

/-- Characters that have a case mapping (used by `capitalize` to find the first letter). -/
def isCased (c : Char) : Bool :=
  upperMap.contains c.toNat || lowerMap.contains c.toNat || titleMap.contains c.toNat

end Font
