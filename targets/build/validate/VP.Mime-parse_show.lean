namespace VP.Mime

structure Mime where
  type : List Char
  sub : List Char
  charset : Option (List Char)
  deriving DecidableEq, Repr

def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def lower (s : List Char) : List Char := s.map lowerC

def tokenC (c : Char) : Bool := c.isAlphanum || c = '-' || c = '+' || c = '.'

/-- Parse `type/subtype` optionally followed by `;charset=value` (no spaces; the subset the browser serves). -/
def parse (s : List Char) : Option Mime :=
  let t := s.takeWhile tokenC
  match s.dropWhile tokenC with
  | '/' :: r =>
    let st := r.takeWhile tokenC
    if t = [] || st = [] then none else
    match r.dropWhile tokenC with
    | [] => some ⟨lower t, lower st, none⟩
    | ';' :: p =>
      let key := p.takeWhile (· != '=')
      match p.dropWhile (· != '=') with
      | '=' :: v => if lower key = "charset".toList && !v.isEmpty && v.all tokenC then some ⟨lower t, lower st, some (lower v)⟩ else some ⟨lower t, lower st, none⟩
      | _ => some ⟨lower t, lower st, none⟩
    | _ => none
  | _ => none

def render (m : Mime) : List Char :=
  m.type ++ ['/'] ++ m.sub ++ (match m.charset with | some c => ";charset=".toList ++ c | none => [])

inductive Kind where
  | html
  | png
  | text
  | download
  deriving DecidableEq, Repr

def kind (m : Mime) : Kind :=
  if m.type = "text".toList && m.sub = "html".toList then .html
  else if m.type = "image".toList && m.sub = "png".toList then .png
  else if m.type = "text".toList then .text
  else .download

def Low (s : List Char) : Prop := lower s = s
def Tok (s : List Char) : Prop := s ≠ [] ∧ ∀ c ∈ s, tokenC c = true


theorem parse_show (m : Mime) (ht : Tok m.type) (hu : Tok m.sub) (lt : Low m.type) (lu : Low m.sub)
    (hc : ∀ c, m.charset = some c → Tok c ∧ Low c) : parse (render m) = some m :=
  by sorry

end VP.Mime
