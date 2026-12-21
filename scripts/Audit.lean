import Mod4B2
import Lean

/-!
Run with `lake env lean scripts/Audit.lean`. First check the public
claims in a downstream file. Then inspect the transitive axiom
dependencies of every declaration in the library.
-/

set_option autoImplicit false

open Mod4B2

example (n r : Nat) (hn : 5 ≤ n) :
    complexity n r = 5 * n / 2 - 3 - (if n % 4 = 2 * r % 4 then 1 else 0) :=
  main_theorem n r hn

example (n r : Nat) : complexity n r = bound n r := exact_size n r

example (n r : Nat) :
    (build n r).valid (List.range n) ∧
    (∀ x : Fin n → Bool, (build n r).run x = decide ((List.ofFn x).count true % 4 = r % 4)) ∧
    (build n r).size = bound n r ∧
    ∀ B : Circuit, B.valid (List.range n) →
      (∀ x : Fin n → Bool, B.run x = decide ((List.ofFn x).count true % 4 = r % 4)) →
      (build n r).size ≤ B.size := by
  obtain ⟨⟨hv,hf⟩,hs,hm⟩ := optimal n r
  exact ⟨hv,hf,hs,fun B h e => hm B ⟨h,e⟩⟩

example : complexity 4 0 = 5 := (exact_size 4 0).trans rfl
example : complexity 4 1 = 7 := (exact_size 4 1).trans rfl
example : complexity 4 2 = 6 := (exact_size 4 2).trans rfl
example : complexity 4 3 = 7 := (exact_size 4 3).trans rfl

example {s : List Nat} (hs : s.Nodup) (hl : s.length = 3) (n : Nat) :
    Cost (inputs s) (atMostOne s) n ↔ 4 ≤ n :=
  minority_size hs hl

example {s : List Nat} (hs : s.Nodup) (hl : s.length = 3) (n : Nat) :
    (∃ C u, Computes (inputs s) C (atMostOne s) ∧ Free (reach (inputs s) C) u ∧
      FullChange s u ∧ C.length ≤ n) ↔ 5 ≤ n :=
  joint_size hs hl

#print axioms Mod4B2.exact_size
#print axioms Mod4B2.optimal

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Mod4B2).isPrefixOf mod do continue
    count := count + 1
    if info.isTheorem then theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{mod} declaration {name} depends on disallowed axiom {ax}"
  if theorems == 0 then throwError "No project theorems were checked"
  logInfo m!"Checked {count} project declarations including {theorems} theorems."
