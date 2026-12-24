namespace VP.Tls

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


theorem appData_before_connected (s : St) (h : s ≠ .connected) : step s .appData = .closed :=

  by
  simp_all
  <;> simp_all [step]
  <;> omega

end VP.Tls
