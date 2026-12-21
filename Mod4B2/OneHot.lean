import Mod4B2.Differentiate

set_option autoImplicit false

namespace Mod4B2

/-!
# Exactly one of four inputs needs seven gates

The Boolean derivative is the complement of three-bit majority.
A private path saves one gate for the first blocking condition, and
at least one for a change of phase across the light assignments.
If there is just one such change, the derivative circuit also has to
provide the fully sensitive side signal, costing an extra gate.
-/

variable {s d : List Nat} {i a k : Nat} {C D : Program} {v : Signal}

theorem one_derivative (hs : s.Nodup) (hp : s.Perm (i::d)) (hl : d.length = 3) :
    deriv i (test s 1) = atMostOne d := by
  have hb : ∀ b x, test s 1 (setBit i b x) = test d (lowerResidue 1 b) x :=
    fun b => congrFun (single_restriction hs hp _ b)
  funext x
  have he : d.countP x < 4 := Nat.lt_of_le_of_lt List.countP_le_length (by omega)
  rw [deriv,hb,hb]
  simp only [lowerResidue,↓reduceIte,test,Nat.mod_eq_of_lt he,atMostOne,lowWeight,Bool.true_and]
  by_cases h : d.countP x = 1
  · simp [h]
  · simp [h]

theorem one_signal (hs : s.Nodup) (hp : s.Perm (i::d)) (hl : d.length = 3)
    (hc : Controls i (test s 1) v) : FullChange d v := by
  intro x hx he
  have ht := one_derivative hs hp hl
  have h1 : deriv i (test s 1) x = true := by rw [ht]; exact atMostOne_light (by omega)
  have h0 : deriv i (test s 1) blank = true := by rw [ht]; exact atMostOne_light (by simp)
  have hv := hc x blank h1 h0 he
  rw [base,single_restriction hs hp] at hv
  simp [test,hx,lowerResidue] at hv

theorem one_budget (hs : s.Nodup) (hp : s.Perm (i::d)) (hl : d.length = 3)
    (hD : Legal (inputs d) D) (ht : Track (reach (inputs d) D) i (test s 1) a k) :
    7 ≤ D.length + a + k := by
  have hd := (hp.nodup_iff.mp hs).tail
  have he := one_derivative hs hp hl
  have hc : Computes (inputs d) D (atMostOne d) :=
    ⟨hD,by rw [← he]; exact ht.diff⟩
  have h4 := four_gates (h := true) hd hl hc
  have ha : a ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := realize_count (s := d) hd (k := 2) (by omega)
    have h := ht.initial e x
    rw [he,atMostOne_iff] at h
    omega
  have hk : k ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := realize_count (s := d) hd (k := 1) (by omega)
    exact one_signal hs hp hl (ht.flat e) x hx rfl
  by_cases h1 : k = 1
  · obtain ⟨v,hv,hh⟩ := ht.one h1
    have := joint_lower hd hl hc hv (one_signal hs hp hl hh)
    omega
  omega

theorem one_hot_four (h : Minimum (inputs s) (test s 1) C)
    (hs : s.Nodup) (hl : s.length = 4) : 7 ≤ C.length := by
  by_cases hn : C.length ≤ 6
  · obtain ⟨i,hi,hu⟩ := private_path hs (by omega) h (by omega)
    obtain ⟨x,y,hxy,he⟩ := test_vital hs (r := 1) (by omega) i hi
    have hp := List.perm_cons_erase hi
    obtain ⟨D,a,k,hD,ht,hb⟩ := hu.input h hp hs (fun hh => he (hh x y hxy))
    have hd : (s.erase i).length = 3 := by rw [List.length_erase_of_mem hi,hl]
    exact Nat.le_trans (one_budget hs hp hd hD ht) hb
  omega

end Mod4B2
