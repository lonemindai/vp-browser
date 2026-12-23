namespace VP.Conn

inductive St where
  | idle
  | sent
  | headers (status : Nat)
  | body (status : Nat) (remaining : Nat)
  | done (status : Nat) (keepAlive : Bool)
  | closed
  deriving DecidableEq, Repr

inductive Ev where
  | send
  | statusLine (code : Nat)
  | headersEnd (contentLength : Nat) (keepAlive : Bool)
  | data (n : Nat)
  | reset
  | peerClose
  deriving DecidableEq, Repr

/-- Transition function; impossible events close the connection (fail closed). -/
def step : St → Ev → St
  | .idle, .send => .sent
  | .sent, .statusLine c => .headers c
  | .headers c, .headersEnd 0 ka => .done c ka
  | .headers c, .headersEnd (n + 1) _ => .body c (n + 1)
  | .body c r, .data n => if n < r then .body c (r - n) else if n = r then .done c true else .closed
  | .done _ true, .reset => .idle
  | _, .peerClose => .closed
  | _, _ => .closed

def run (s : St) (es : List Ev) : St := es.foldl step s

/-- Bytes delivered to the page by a run (only `data` accepted in a body state counts). -/
def delivered : St → List Ev → Nat
  | _, [] => 0
  | s, e :: es =>
    (match s, e with
     | .body _ r, .data n => if n ≤ r then n else 0
     | _, _ => 0) + delivered (step s e) es

def isClosed : St → Bool
  | .closed => true
  | _ => false


theorem done_status (es : List Ev) (code : Nat) (ka : Bool)
    (h : run .idle es = .done code ka) : ∃ pre post, es = pre ++ [.statusLine code] ++ post :=
  by sorry

end VP.Conn
