import Mod4B2.OneHot
import Mod4B2.Equal
import Mod4B2.Formula
import Mod4B2.Elimination

set_option autoImplicit false

namespace Mod4B2

/-!
# Completing the small lower bounds

Complementing all inputs exchanges the two middle residues at n=3
and the odd residues at n=4. Fixing a repeated input at one reduces
weight two on four inputs to weight one on three inputs.
-/

def invert (x : Input) : Input := fun i => !(x i)

theorem weight_invert (s : List Nat) (x : Input) :
    s.countP (invert x) + s.countP x = s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    have he : invert x i = !(x i) := rfl
    cases hx : x i <;> simp [he,hx] <;> omega

theorem reflect_cost {s : List Nat} {r a k : Nat}
    (h : Cost (inputs s) (test s r) k) (ha : (r+a)%4 = s.length%4) :
    Cost (inputs s) (test s a) k := by
  have he : test s r ∘ invert = test s a := by
    funext x
    have := weight_invert s x
    apply Bool.eq_iff_iff.mpr
    simp only [test,Function.comp_apply,decide_eq_true_eq]
    omega
  have hs : Sim invert (inputs s) (inputs s) := by
    rintro w (rfl|⟨i,hi,rfl⟩)
    · exact Free.of_mem (u := zero) (.inl rfl)
    · exact ⟨bit i,bit_mem hi,Bool.not,fun _ => rfl⟩
  obtain ⟨C,hC,hl⟩ := h
  obtain ⟨D,hD,hm⟩ := hC.restrict hs
  rw [he] at hD
  exact ⟨D,hD,by omega⟩

variable {s : List Nat} {C : Program} {r : Nat}

theorem one_three (h : Computes (inputs s) C (test s 1)) (hs : s.Nodup)
    (hl : s.length = 3) : 4 ≤ C.length := by
  rw [← lowWeight_false hl] at h
  exact four_gates hs hl h

theorem two_four (h : Minimum (inputs s) (test s 2) C) (hs : s.Nodup)
    (hl : s.length = 4) : 6 ≤ C.length := by
  obtain ⟨d,D,hd,he,hD,hn⟩ := h.two hs (by omega) true
  rw [← test_mod] at hD
  have := one_three (s := d) (C := D) hD hd (by omega)
  omega

theorem three_lower (h : Minimum (inputs s) (test s r) C) (hs : s.Nodup)
    (hl : s.length = 3) (hr : r < 4) : bound 3 r ≤ C.length := by
  have hw := needs_inputs h hs (by omega) (by omega)
  by_cases he : r = 0 ∨ r = 3
  · rw [bound,Nat.mod_eq_of_lt hr,ite_eq_left he]
    omega
  rw [bound,Nat.mod_eq_of_lt hr,ite_eq_right he]
  have hr' : r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl|rfl
  · exact one_three h.toComputes hs hl
  obtain ⟨D,hD,hn⟩ := reflect_cost (a := 1) h.toComputes.cost (by omega)
  exact Nat.le_trans (one_three hD hs hl) hn

theorem four_lower (h : Minimum (inputs s) (test s r) C) (hs : s.Nodup)
    (hl : s.length = 4) (hr : r < 4) : bound 4 r ≤ C.length := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl|rfl|rfl|rfl
  · exact equal_min h hs hl
  · exact one_hot_four h hs hl
  · exact two_four h hs hl
  · obtain ⟨D,hD,hn⟩ := (reflect_cost (a := 1) h.toComputes.cost (by omega)).minimum
    exact Nat.le_trans (one_hot_four hD hs hl) hn

theorem small_lower (h : Minimum (inputs s) (test s r) C)
    (hs : s.Nodup) (hl : s.length ≤ 4) : bound s.length r ≤ C.length := by
  rw [← bound_mod s.length r]
  rw [← test_mod s r] at h
  generalize he : r%4 = a at h ⊢
  have hr : a < 4 := by omega
  have hm : s.length = 0 ∨ s.length = 1 ∨ s.length = 2 ∨ s.length = 3 ∨ s.length = 4 := by omega
  rcases hm with h0|h1|h2|h3|h4
  · rw [h0]; exact Nat.zero_le _
  · rw [h1]; exact Nat.zero_le _
  · rw [h2,bound]
    split
    · exact Nat.zero_le _
    · have := needs_inputs h hs (by omega) (by omega)
      omega
  · rw [h3]; exact three_lower h hs h3 hr
  · rw [h4]; exact four_lower h hs h4 hr

end Mod4B2
