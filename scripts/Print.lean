import Mod4B2

/-!
Run with `lake env lean --run scripts/Print.lean n r`.
Each g-line denotes one binary gate, displayed in algebraic normal
form. The final unary map is free.
-/

set_option autoImplicit false

open Mod4B2

private def wire (k : Nat) : Wire → String
  | .low => "0"
  | .input i => s!"x{i}"
  | .prev j => s!"g{k - 1 - j}"

private def polynomial (o : Op) (x y : String) : String :=
  let p := Polynomial.ofOp o
  let terms := [(p.constant,"1"), (p.left,x), (p.right,y), (p.product,x ++ "*" ++ y)]
  let active := (terms.filter Prod.fst).map Prod.snd
  if active.isEmpty then "0" else String.intercalate " + " active

private def display (n r : Nat) : IO Unit := do
  let c := build n r
  IO.println s!"# n = {n}, r = {r % 4}, gates = {c.size}, arithmetic over GF(2)"
  for g in c.gates.reverse, k in [0:c.size] do
    IO.println s!"g{k} = {polynomial g.op (wire k g.left) (wire k g.right)}"
  let out := polynomial (fun x _ => c.readout x) (wire c.size c.output) "0"
  IO.println s!"out = {out}"

def main (args : List String) : IO UInt32 := do
  if let [some n, some r] := args.map String.toNat? then
    display n r
    return 0
  IO.eprintln "Usage: lake env lean --run scripts/Print.lean <n> <r> (two natural numbers)"
  return 2
