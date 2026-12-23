--@ns VP.Tree
--@component L-HTML-TREE | browser engine: HTML tree construction from tokens (open-element stack, implied end tags, text)
inductive Tok where
  | start (tag : Nat)
  | stop (tag : Nat)
  | text (s : List Char)
  deriving DecidableEq, Repr

inductive Node where
  | el (tag : Nat) (kids : List Node)
  | txt (s : List Char)
  deriving Repr

-- Serialize a tree back to tokens.
mutual
def toks : Node → List Tok
  | .el t ks => .start t :: toksL ks ++ [.stop t]
  | .txt s => [.text s]
def toksL : List Node → List Tok
  | [] => []
  | n :: ns => toks n ++ toksL ns
end

/-- Tree builder: a stack of (tag, children-so-far reversed); `stop t` closes up to the nearest open `t`
    (implied end tags for anything above it); a `stop` with no matching open element is ignored. -/
abbrev Frame := Nat × List Node

def close (f : Frame) : Node := .el f.1 f.2.reverse

def push (n : Node) : List Frame → List Frame
  | (t, ks) :: fs => (t, n :: ks) :: fs
  | [] => []

def popTo (t : Nat) : List Frame → Option (List Frame)
  | [] => none
  | [_] => none
  | f :: (g1, g2) :: fs => if f.1 = t then some ((g1, close f :: g2) :: fs) else popTo t ((g1, close f :: g2) :: fs)
termination_by st => st.length

def stepB (st : List Frame) : Tok → List Frame
  | .start t => (t, []) :: st
  | .stop t => (popTo t st).getD st
  | .text s => push (.txt s) st

/-- Close every open element at end of input. -/
def finish : List Frame → List Node
  | [] => []
  | [f] => f.2.reverse
  | f :: (g1, g2) :: fs => finish ((g1, close f :: g2) :: fs)
termination_by st => st.length

/-- Build under a document root frame (tag 0). -/
def build (ts : List Tok) : List Node := finish (ts.foldl stepB [(0, [])])

def depthOK : List Frame → Prop := fun st => st ≠ []

def countText : List Tok → Nat
  | [] => 0
  | .text _ :: ts => countText ts + 1
  | _ :: ts => countText ts

mutual
def nText : Node → Nat
  | .el _ ks => nTextL ks
  | .txt _ => 1
def nTextL : List Node → Nat
  | [] => 0
  | n :: ns => nText n + nTextL ns
end

--@thm stepB_ne_nil
theorem stepB_ne_nil (st : List Frame) (t : Tok) (h : st ≠ []) : stepB st t ≠ []
--@thm push_length
theorem push_length (n : Node) (st : List Frame) : (push n st).length = st.length
--@thm popTo_length
theorem popTo_length (t : Nat) (st st' : List Frame) (h : popTo t st = some st') : st'.length < st.length
--@thm build_text_only
theorem build_text_only (ss : List (List Char)) : build (ss.map Tok.text) = ss.map Node.txt
--@thm build_nil
theorem build_nil : build [] = []
--@thm countText_append
theorem countText_append (a b : List Tok) : countText (a ++ b) = countText a + countText b
--@thm countText_toks
theorem countText_toks (n : Node) : countText (toks n) = nText n
--@thm build_single
theorem build_single (t : Nat) (s : List Char) (ht : t ≠ 0) :
    build [.start t, .text s, .stop t] = [.el t [.txt s]]
--@thm build_implied_end
theorem build_implied_end (t u : Nat) (ht : t ≠ 0) (hu : u ≠ t) (hu0 : u ≠ 0) :
    build [.start t, .start u, .stop t] = [.el t [.el u []]]
--@thm stray_stop_ignored
theorem stray_stop_ignored (t : Nat) (ht : t ≠ 0) (ts : List Tok) : build (.stop t :: ts) = build ts
--@test
#guard (match build [.start 1, .text ['a'], .start 2, .text ['b'], .stop 2, .stop 1, .text ['c']] with
  | [.el 1 [.txt ['a'], .el 2 [.txt ['b']]], .txt ['c']] => true | _ => false)
#guard (match build [.start 1, .start 2, .stop 1] with | [.el 1 [.el 2 []]] => true | _ => false)
#guard (match build [.start 1, .text ['x']] with | [.el 1 [.txt ['x']]] => true | _ => false)
#guard (match build [.stop 7, .text ['x']] with | [.txt ['x']] => true | _ => false)
