namespace VP.Tree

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


theorem push_length (n : Node) (st : List Frame) : (push n st).length = st.length :=

  by
  induction st
  all_goals simp [popTo, stepB, push, close, depthOK, nText, nTextL, build, push_length]
  <;> omega
  <;> simp_all [depthOK, countText, push_length]
  <;> omega

end VP.Tree
