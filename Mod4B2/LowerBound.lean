import Mod4B2.Small

set_option autoImplicit false

namespace Mod4B2

/-!
# Strong induction on the number of inputs

A repeated input suffices at five inputs and for the odd residues at
six. The three-or-five gate descent handles all remaining sizes.
-/

theorem odd_choice (r : Nat) :
    (lowerResidue r (decide (r%2 = 0))) % 2 = 1 := by
  by_cases he : r%2 = 0
  · simp [he,lowerResidue]; omega
  · simp [he,lowerResidue]; omega

theorem single_bound {n : Nat} (hl : 5 ≤ n) (r b : Nat) :
    bound (n+1) r ≤ bound n b + 3 := by
  rw [bound_large (by omega),bound_large hl]
  exact formula_single hl r b

theorem pair_bound {n r : Nat} (hl : 4 ≤ n) (hr : n ≠ 4 ∨ r%2 = 0) :
    bound (n+2) r ≤ bound n (r+3) + 5 := by
  by_cases h : n = 4
  · subst n
    have := hr.resolve_left (by simp)
    rw [bound_large (by decide),bound,formula]
    split <;> split <;> (try split) <;> omega
  have hn : 5 ≤ n := by omega
  rw [bound_large (by omega),bound_large hn,formula_pair hn]
  exact Nat.le_refl _

theorem two_bound {n r : Nat} (hn : n = 4 ∨ (n = 5 ∧ r%2 = 1)) :
    bound (n+1) r ≤ bound n (lowerResidue r (decide (r%2 = 0))) + 2 := by
  have he := odd_choice r
  rcases hn with rfl|⟨rfl,hr⟩
  · rw [bound_large (by decide),formula,bound]
    split <;> split <;> (try split) <;> omega
  · rw [bound_large (by decide),bound_large (by decide),formula,formula]
    split <;> split <;> omega

theorem lower_bound {s : List Nat} {C : Program} {r : Nat}
    (hs : s.Nodup) (h : Computes (inputs s) C (test s r)) : bound s.length r ≤ C.length := by
  generalize he : s.length = n
  induction n using Nat.strongRecOn generalizing s r C with
  | ind n ih =>
    obtain ⟨B,hB,hb⟩ := h.cost.minimum
    apply Nat.le_trans _ hb
    by_cases h0 : s.length ≤ 4
    · rw [← he]; exact small_lower hB hs h0
    by_cases h1 : n = 5 ∨ (n = 6 ∧ r%2 = 1)
    · obtain ⟨d,D,hd,hl,hD,hn⟩ := hB.two hs (by omega) (decide (r%2 = 0))
      have ht := ih d.length (by omega) hd hD rfl
      have hw := two_bound (n := d.length) (r := r) (by omega)
      rw [hl,he] at hw
      omega
    rcases hB.descend hs (by omega) with ⟨d,b,D,hd,hl,hD,hn⟩ | ⟨d,D,hd,hl,hD,hn⟩
    · have ht := ih d.length (by omega) hd hD rfl
      have hw := single_bound (n := d.length) (by omega) r (lowerResidue r b)
      rw [hl,he] at hw
      omega
    · have ht := ih d.length (by omega) hd hD rfl
      have hw := pair_bound (n := d.length) (r := r) (by omega) (by omega)
      rw [hl,he] at hw
      omega

end Mod4B2
