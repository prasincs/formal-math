/-! Compiled engine: reads `name<TAB>op w [m] args... expected` lines, computes the op on runtime values and prints
`name <decide (result = expected)> <result>`. Widths are runtime values too. -/
def chk {w : Nat} (r : BitVec w) (e : String) : String :=
  s!"{decide (r = BitVec.ofNat w e.toNat!)} {r.toNat}"
def chkB (r : Bool) (e : String) : String := s!"{decide (r = (e == "true"))} {r}"

def run (op : String) (a : Array String) : Option String :=
  let n (i : Nat) : Nat := (a[i]?.bind String.toNat?).getD 0
  let w := n 0
  let x : BitVec w := .ofNat w (n 1)
  let y : BitVec w := .ofNat w (n 2)
  let e2 := a[a.size - 1]!
  match op with
  | "add" => chk (x + y) e2 | "sub" => chk (x - y) e2 | "mul" => chk (x * y) e2
  | "neg" => chk (-x) e2 | "abs" => chk x.abs e2
  | "and" => chk (x &&& y) e2 | "or" => chk (x ||| y) e2 | "xor" => chk (x ^^^ y) e2 | "not" => chk (~~~x) e2
  | "udiv" => chk (x.udiv y) e2 | "umod" => chk (x.umod y) e2 | "sdiv" => chk (x.sdiv y) e2
  | "srem" => chk (x.srem y) e2 | "smod" => chk (x.smod y) e2
  | "smtUDiv" => chk (x.smtUDiv y) e2 | "smtSDiv" => chk (x.smtSDiv y) e2
  | "shiftLeft" => chk (x.shiftLeft (n 2)) e2 | "ushiftRight" => chk (x.ushiftRight (n 2)) e2
  | "sshiftRight" => chk (x.sshiftRight (n 2)) e2
  | "rotateLeft" => chk (x.rotateLeft (n 2)) e2 | "rotateRight" => chk (x.rotateRight (n 2)) e2
  | "signExtend" => chk ((BitVec.ofNat w (n 2)).signExtend (n 1)) e2
  | "zeroExtend" => chk ((BitVec.ofNat w (n 2)).zeroExtend (n 1)) e2
  | "extractLsb'" => chk ((BitVec.ofNat w (n 3)).extractLsb' (n 1) (n 2)) e2
  | "append" => chk (BitVec.append (BitVec.ofNat w (n 2)) (BitVec.ofNat (n 1) (n 3))) e2
  | "replicate" => chk ((BitVec.ofNat w (n 2)).replicate (n 1)) e2
  | "toInt" => let r := x.toInt; some s!"{decide (r = e2.toInt!)} {r}"
  | "ofInt" => chk (BitVec.ofInt w a[1]!.toInt!) e2
  | "toNat" => let r := x.toNat; some s!"{decide (r = e2.toNat!)} {r}"
  | "ofNat" => chk (BitVec.ofNat w (n 1)) e2
  | "msb" => chkB x.msb e2 | "getLsbD" => chkB (x.getLsbD (n 2)) e2 | "getMsbD" => chkB (x.getMsbD (n 2)) e2
  | "slt" => chkB (x.slt y) e2 | "sle" => chkB (x.sle y) e2 | "ult" => chkB (x.ult y) e2 | "ule" => chkB (x.ule y) e2
  | _ => none

partial def loop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let l : String := String.ofList (l.toList.filter (· != '\n'))
  if !l.isEmpty then
    match l.splitOn "\t" with
    | [name, inp] =>
      match inp.splitOn " " with
      | op :: rest => match run op rest.toArray with
        | some r => o.putStrLn s!"{name} {r}"
        | none => throw (IO.userError s!"unknown op {op}")
      | _ => throw (IO.userError "bad line")
    | _ => throw (IO.userError "bad line")
  loop h o

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
