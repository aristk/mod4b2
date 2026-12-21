set_option autoImplicit false

namespace Mod4B2

/-!
# The claimed value, including all small cases

The natural number r is interpreted modulo four. The single-gate
discount in the main formula only applies from five inputs on.
-/

def formula (n r : Nat) : Nat :=
  5*n / 2 - 3 - (if n%4 = 2*r%4 then 1 else 0)

def bound (n r : Nat) : Nat :=
  match n with
  | 0 | 1 => 0
  | 2 => if r%4 = 3 then 0 else 1
  | 3 => if r%4 = 0 ∨ r%4 = 3 then 2 else 4
  | 4 => if r%4 = 0 then 5 else if r%4 = 2 then 6 else 7
  | n+5 => formula (n+5) r

theorem bound_large {n : Nat} (h : 5 ≤ n) (r : Nat) : bound n r = formula n r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

theorem bound_mod (n r : Nat) : bound n (r%4) = bound n r := by
  by_cases hn : 5 ≤ n
  · rw [bound_large hn,bound_large hn]
    unfold formula
    have he : 2*(r%4)%4 = 2*r%4 := by omega
    rw [he]
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [bound]

theorem formula_pair {n : Nat} (h : 5 ≤ n) (r : Nat) :
    formula (n+2) r = formula n (r+3) + 5 := by
  unfold formula
  split <;> split <;> omega

theorem formula_single {n : Nat} (h : 5 ≤ n) (r a : Nat) :
    formula (n+1) r ≤ formula n a + 3 := by
  unfold formula
  split <;> split <;> omega

end Mod4B2
