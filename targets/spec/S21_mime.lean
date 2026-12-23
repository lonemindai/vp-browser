--@ns VP.Mime
--@component S-PARSE-MIME | substrate/parsers: Content-Type parsing (essence, charset parameter) and the page-kind dispatch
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

--@thm lower_idem
theorem lower_idem (s : List Char) : lower (lower s) = lower s
--@thm parse_lower
theorem parse_lower (s : List Char) (m : Mime) (h : parse s = some m) : Low m.type ∧ Low m.sub
--@thm parse_type_ne_nil
theorem parse_type_ne_nil (s : List Char) (m : Mime) (h : parse s = some m) : m.type ≠ [] ∧ m.sub ≠ []
--@thm parse_show_nocs
theorem parse_show_nocs (t u : List Char) (ht : Tok t) (hu : Tok u) (lt : Low t) (lu : Low u) :
    parse (render ⟨t, u, none⟩) = some ⟨t, u, none⟩
--@thm parse_show
theorem parse_show (m : Mime) (ht : Tok m.type) (hu : Tok m.sub) (lt : Low m.type) (lu : Low m.sub)
    (hc : ∀ c, m.charset = some c → Tok c ∧ Low c) : parse (render m) = some m
--@thm kind_html
theorem kind_html (cs : Option (List Char)) : kind ⟨"text".toList, "html".toList, cs⟩ = .html
--@thm kind_charset_irrelevant
theorem kind_charset_irrelevant (m : Mime) (c : Option (List Char)) : kind { m with charset := c } = kind m
--@thm parse_upper_html
theorem parse_upper_html : (parse "TEXT/HTML;Charset=UTF-8".toList).map kind = some .html
--@test
#guard parse "text/html;charset=utf-8".toList = some ⟨"text".toList, "html".toList, some "utf-8".toList⟩
#guard parse "Image/PNG".toList = some ⟨"image".toList, "png".toList, none⟩
#guard parse "text".toList = none
#guard parse "/html".toList = none
#guard (parse "application/octet-stream".toList).map kind = some .download
#guard parse (render ⟨"text".toList, "plain".toList, some "us-ascii".toList⟩) = some ⟨"text".toList, "plain".toList, some "us-ascii".toList⟩
