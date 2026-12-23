--@ns VP.Tls
--@component S-TLS-STATE | substrate/network: TLS 1.3 client handshake state machine (RFC 8446 §A.1) over HACL* primitives
inductive St where
  | start
  | waitSH
  | waitEE
  | waitCertCR
  | waitCV
  | waitFin
  | connected
  | closed
  deriving DecidableEq, Repr

inductive Msg where
  | sendCH
  | serverHello (ok : Bool)
  | encExt
  | cert
  | certVerify (sigOk : Bool)
  | finished (macOk : Bool)
  | appData
  | alert
  deriving DecidableEq, Repr

def step : St → Msg → St
  | .start, .sendCH => .waitSH
  | .waitSH, .serverHello true => .waitEE
  | .waitEE, .encExt => .waitCertCR
  | .waitCertCR, .cert => .waitCV
  | .waitCV, .certVerify true => .waitFin
  | .waitFin, .finished true => .connected
  | .connected, .appData => .connected
  | _, _ => .closed

def run (s : St) (ms : List Msg) : St := ms.foldl step s

/-- Application data the client accepts: only in `connected`. -/
def accepted : St → List Msg → Nat
  | _, [] => 0
  | s, m :: ms => (if s = .connected ∧ m = .appData then 1 else 0) + accepted (step s m) ms

def handshake : List Msg := [.sendCH, .serverHello true, .encExt, .cert, .certVerify true, .finished true]

--@thm step_closed
theorem step_closed (m : Msg) : step .closed m = .closed
--@thm run_closed
theorem run_closed (ms : List Msg) : run .closed ms = .closed
--@thm alert_closes
theorem alert_closes (s : St) : step s .alert = .closed
--@thm run_append
theorem run_append (s : St) (a b : List Msg) : run s (a ++ b) = run (run s a) b
--@thm handshake_connects
theorem handshake_connects : run .start handshake = .connected
--@thm connected_stays
theorem connected_stays (n : Nat) : run .connected (List.replicate n .appData) = .connected
--@thm bad_sig_closes
theorem bad_sig_closes (s : St) : step s (.certVerify false) = .closed
--@thm bad_mac_closes
theorem bad_mac_closes (s : St) : step s (.finished false) = .closed
--@thm appData_before_connected
theorem appData_before_connected (s : St) (h : s ≠ .connected) : step s .appData = .closed
--@thm accepted_closed
theorem accepted_closed (ms : List Msg) : accepted .closed ms = 0
--@thm connected_needs_verify
theorem connected_needs_verify (ms : List Msg) (h : run .start ms = .connected) : .certVerify true ∈ ms ∧ .finished true ∈ ms
--@thm connected_prefix
theorem connected_prefix (ms : List Msg) (h : run .start ms = .connected) : handshake.IsPrefix ms
--@thm accepted_le
theorem accepted_le (s : St) (ms : List Msg) : accepted s ms ≤ ms.length
--@thm no_data_without_handshake
theorem no_data_without_handshake (ms : List Msg) (h : ¬ handshake.IsPrefix ms) : accepted .start ms = 0
--@test
#guard run .start (handshake ++ [.appData, .appData]) = .connected
#guard accepted .start (handshake ++ [.appData, .appData, .alert, .appData]) = 2
#guard run .start [.sendCH, .serverHello true, .encExt, .cert, .certVerify false, .finished true] = .closed
#guard accepted .start [.appData, .sendCH] = 0
