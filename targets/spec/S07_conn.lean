--@ns VP.Conn
--@component S-HTTP-CONN | substrate/HTTP: HTTP/1.1 client connection state machine (send, status, headers, body, keep-alive/close)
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

--@thm step_closed
theorem step_closed (e : Ev) : step .closed e = .closed
--@thm run_closed
theorem run_closed (es : List Ev) : run .closed es = .closed
--@thm run_append
theorem run_append (s : St) (a b : List Ev) : run s (a ++ b) = run (run s a) b
--@thm peerClose_closes
theorem peerClose_closes (s : St) : step s .peerClose = .closed
--@thm idle_needs_send
theorem idle_needs_send (e : Ev) (h : e ≠ .send) : step .idle e = .closed
--@thm body_remaining_pos
theorem body_remaining_pos (s : St) (e : Ev) (c r : Nat) (h : step s e = .body c r) : 0 < r
--@thm body_decreases
theorem body_decreases (c r n : Nat) (c' r' : Nat) (hn : 0 < n) (h : step (.body c r) (.data n) = .body c' r') :
    r' < r ∧ c' = c
--@thm delivered_closed
theorem delivered_closed (es : List Ev) : delivered .closed es = 0
--@thm delivered_body
theorem delivered_body (c r : Nat) (es : List Ev) (h : Ev.reset ∉ es) : delivered (.body c r) es ≤ r
--@thm exact_body_done
theorem exact_body_done (c r : Nat) (h : 0 < r) : step (.body c r) (.data r) = .done c true
--@thm full_exchange
theorem full_exchange (code len : Nat) (h : 0 < len) :
    run .idle [.send, .statusLine code, .headersEnd len true, .data len] = .done code true
--@thm keepalive_cycle
theorem keepalive_cycle (code len : Nat) (h : 0 < len) :
    run .idle [.send, .statusLine code, .headersEnd len true, .data len, .reset] = .idle
--@thm done_status
theorem done_status (es : List Ev) (code : Nat) (ka : Bool)
    (h : run .idle es = .done code ka) : ∃ pre post, es = pre ++ [.statusLine code] ++ post
--@thm full_delivered
theorem full_delivered (code len : Nat) (h : 0 < len) :
    delivered .idle [.send, .statusLine code, .headersEnd len true, .data len] = len
--@test
#guard run .idle [.send, .statusLine 200, .headersEnd 5 true, .data 2, .data 3] = .done 200 true
#guard run .idle [.send, .statusLine 200, .headersEnd 5 true, .data 6] = .closed
#guard delivered .idle [.send, .statusLine 200, .headersEnd 5 true, .data 2, .data 3] = 5
#guard run .idle [.statusLine 200] = .closed
#guard delivered (.body 200 5) [.data 5, .reset, .send, .statusLine 200, .headersEnd 4 true, .data 4] = 9
