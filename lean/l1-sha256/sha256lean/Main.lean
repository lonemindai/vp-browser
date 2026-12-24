import Sha256
/-!
`sha256sum-lean [FILE]...` — prints `<64 hex>  <name>` per file like GNU coreutils `sha256sum`
(binary-safe; text and binary mode are identical on Linux). No FILE, or FILE = `-`, reads stdin.
Names containing `\`, newline or carriage return are escaped and the line is prefixed with `\`,
as coreutils 9.4 does. Unreadable files: message on stderr, exit status 1, as coreutils.
-/
open Sha256

/-- coreutils 9.4 `--tag`-less output escaping of file names. -/
def escapeName (name : String) : Bool × String :=
  if name.any (fun c => c == '\\' || c == '\n' || c == '\r') then
    (true, name.foldl (fun acc c =>
      if c == '\\' then acc ++ "\\\\" else if c == '\n' then acc ++ "\\n"
      else if c == '\r' then acc ++ "\\r" else acc.push c) "")
  else (false, name)

def hashName (name : String) : IO State := do
  if name == "-" then
    let st ← IO.getStdin
    hashStream st.read
  else
    let h ← IO.FS.Handle.mk name .read
    hashStream h.read

def main (args : List String) : IO UInt32 := do
  let mut names : Array String := #[]
  let mut endOpts := false
  for a in args do
    if !endOpts && a == "--" then endOpts := true
    else if !endOpts && a.startsWith "-" && a != "-" then
      IO.eprintln s!"sha256sum-lean: unrecognized option '{a}' (no options are implemented)"
      return 1
    else names := names.push a
  if names.isEmpty then names := #["-"]
  let out ← IO.getStdout
  let mut rc : UInt32 := 0
  for n in names do
    try
      let s ← hashName n
      let (esc, shown) := escapeName n
      out.putStr ((if esc then "\\" else "") ++ s.hex ++ "  " ++ shown ++ "\n")
    catch e =>
      out.flush
      IO.eprintln s!"sha256sum-lean: {n}: {e}"
      rc := 1
  out.flush
  return rc
