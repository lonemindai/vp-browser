import Http
/-!
`httpparse` driver. IO only here; the parser and printer are the pure functions in `Http`.

* `httpparse corpus FILE`   — FILE has one hex-encoded input per line; prints one JSON line per input.
* `httpparse bench FILE N`  — parses every input N times; prints bytes, messages, ns.
* `httpparse roundtrip FILE` — for every accepted input m: checks parse (print m) = ok m at runtime.
-/
open Http

def hexNib (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else c.toNat - 55

def unhex (s : String) : Bytes :=
  let cs := s.toList
  let rec go : List Char → Bytes
    | a :: b :: t => UInt8.ofNat (hexNib a * 16 + hexNib b) :: go t
    | _ => []
  go cs

def hexB (b : Bytes) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (b.foldr (fun c acc => d[c.toNat / 16]! :: d[c.toNat % 16]! :: acc) [])

def jstr (s : String) : String := "\"" ++ hexB s.toUTF8.toList ++ "\""
def jb (b : Bytes) : String := "\"" ++ hexB b ++ "\""

def fieldsJ (fs : List Field) : String :=
  "[" ++ ",".intercalate (fs.map fun f => "[" ++ jb f.name ++ "," ++ jb f.value ++ "]") ++ "]"

def msgJ (m : Message) (rest : Bytes) : String :=
  let st := match m.start with
    | .request me t ma mi => s!"\"kind\":\"request\",\"method\":{jb me},\"target\":{jb t},\"major\":{ma.toNat - 48},\"minor\":{mi.toNat - 48}"
    | .status ma mi code reason => s!"\"kind\":\"response\",\"code\":{decVal code},\"reason\":{jb reason},\"major\":{ma.toNat - 48},\"minor\":{mi.toNat - 48}"
  let body := match m.body with
    | .bytes d => s!"\"body\":{jb d},\"chunks\":null,\"trailers\":[]"
    | .chunked cs ts => s!"\"body\":{jb cs.flatten},\"chunks\":[{",".intercalate (cs.map fun c => toString c.length)}],\"trailers\":{fieldsJ ts}"
  "{\"ok\":true," ++ st ++ ",\"headers\":" ++ fieldsJ m.fields ++ "," ++ body ++ ",\"rest\":" ++ jb rest ++ "}"

def oneJ (s : Bytes) : String :=
  match messageP s with
  | .ok (m, rest) => msgJ m rest
  | .error e => "{\"ok\":false,\"err\":" ++ jstr e ++ "}"

def readInputs (path : String) : IO (Array Bytes) := do
  let txt ← IO.FS.readFile path
  return (txt.splitOn "\n").filter (· ≠ "") |>.map unhex |>.toArray

def runCorpus (path : String) : IO Unit := do
  let ins ← readInputs path
  for s in ins do
    IO.println (oneJ s)

def isOk : Except String Message → Bool
  | .ok _ => true
  | .error _ => false

def runBench (path : String) (n : Nat) : IO Unit := do
  let ins ← readInputs path
  let bytes := ins.foldl (fun a s => a + s.length) 0
  let mut okc := 0
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do
    for s in ins do
      if isOk (parse s) then okc := okc + 1
  let t1 ← IO.monoNanosNow
  IO.println s!"inputs={ins.size} bytes_per_pass={bytes} passes={n} ok_parses={okc} ns={t1 - t0}"

def runRoundtrip (path : String) : IO Unit := do
  let ins ← readInputs path
  let mut acc := 0
  let mut good := 0
  for s in ins do
    match parse s with
    | .ok m =>
      acc := acc + 1
      match parse (print m) with
      | .ok m' => if print m' == print m then good := good + 1
      | .error _ => pure ()
    | .error _ => pure ()
  IO.println s!"accepted={acc} reprinted_and_reparsed_identically={good}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["corpus", p] => runCorpus p; return 0
  | ["bench", p, n] => runBench p n.toNat!; return 0
  | ["roundtrip", p] => runRoundtrip p; return 0
  | _ => IO.eprintln "usage: httpparse corpus FILE | bench FILE N | roundtrip FILE"; return 2
