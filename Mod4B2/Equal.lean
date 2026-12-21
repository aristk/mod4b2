import Mod4B2.Three

set_option autoImplicit false

namespace Mod4B2

/-!
# Divisibility by four on four inputs

This predicate tests equality of all four bits. Identifying the
operands of a first parity gate leaves the three-bit equality test.
-/

def equalBits : Ternary := fun a b c => decide (a = b ∧ b = c)

theorem equal_rigid : Rigid equalBits := by
  constructor
  · -- Equal pairs force the third input, and a mixed pair rejects.
    apply three_residuals false false true true false true false false true <;> decide
  constructor <;> apply three_residuals false false true true false true false false true <;> decide

variable {s : List Nat} {i j k l : Nat} {g : Gate} {C : Program}

theorem equal_lower (hs : [i,k,l].Nodup) :
    ¬ Cost (inputs [i,k,l]) (fun x => equalBits (x i) (x k) (x l)) 2 := by
  rw [← scope_bits]
  exact equal_rigid.lower (triple i k l)
    (fun _ _ _ => (triple_bits hs _ _ _).1)
    (fun _ _ _ => (triple_bits hs _ _ _).2.1)
    (fun _ _ _ => (triple_bits hs _ _ _).2.2)
    (fun a b c => by simp only [(triple_bits hs a b c).1,
      (triple_bits hs a b c).2.1,(triple_bits hs a b c).2.2])

theorem equal_four (i j k l : Nat) (x : Input) :
    test [i,j,k,l] 0 x = decide (x i = x j ∧ x j = x k ∧ x k = x l) := by
  simp only [test,List.countP_cons,List.countP_nil]
  cases x i <;> cases x j <;> cases x k <;> cases x l <;> rfl

theorem equal_side (hs : [i,j,k,l].Nodup) (b : Bool) :
    ∃ x y : Input, x i = b ∧ y i = b ∧ Except j x y ∧
      test [i,j,k,l] 0 x ≠ test [i,j,k,l] 0 y := by
  let x : Input := fun _ => b
  have hn : i ≠ j := by simp at hs; exact hs.1.1
  refine ⟨x,setBit j (!b) x,rfl,setBit_ne hn _ x,
    fun a ha => (setBit_ne ha _ x).symm,?_⟩
  rw [equal_four,equal_four,setBit_ne hn,setBit_eq]
  simp [x]

theorem identify_sim (i j k l : Nat) : Sim (fun x => setBit j (x i) x)
    (inputs [i,j,k,l]) (inputs [i,k,l]) := by
  rintro v (rfl | ⟨a,ha,rfl⟩)
  · exact Free.of_mem (u := zero) (.inl rfl)
  by_cases e : a = j
  · subst a
    exact ⟨bit i,bit_mem (by simp),id,fun _ => setBit_eq _ _ _⟩
  exact ⟨bit a,bit_mem (by simpa [e] using ha),id,fun x => setBit_ne e _ x⟩

theorem identify_lower (h : Minimum (inputs [i,j,k,l]) (test [i,j,k,l] 0) (g::C))
    (hs : [i,j,k,l].Nodup) (ht : Takes g (bit i) (bit j)) (ha : Avoids C (bit j)) :
    5 ≤ (g::C).length := by
  obtain ⟨p,hp⟩ := h.single_side ht ha (equal_side hs)
  let ρ := fun x : Input => setBit j (x i) x
  have hs' : [i,k,l].Nodup := hs.sublist (.cons_cons _ (.cons _ (.refl _)))
  have hn := hs
  simp at hn
  have hi : i ≠ j := hn.1.1
  have hk : k ≠ j := Ne.symm hn.2.1.1
  have hl : l ≠ j := Ne.symm hn.2.1.2
  have hq : Fixed (g.out ∘ ρ) := ⟨p,fun x => by
    simp [ρ,hp,setBit_ne hi]⟩
  have he : test [i,j,k,l] 0 ∘ ρ = fun x => equalBits (x i) (x k) (x l) := by
    funext x
    simp [ρ,equal_four,setBit_ne hi,setBit_ne hk,setBit_ne hl,equalBits]
  have hf : ¬ Fixed (test [i,j,k,l] 0 ∘ ρ) := by
    intro hfix
    rw [he] at hfix
    exact equal_lower hs' ((hfix.free (S := inputs [i,k,l]) (u := zero) (.inl rfl)).cost.weaken
      (by decide))
  obtain ⟨a,hu,hr⟩ := h.active (not_unary_of_fixed hq hf)
  have hand : a ∈ deleted ρ C := mem_deleted.mpr ⟨hu,hq.reader hr⟩
  obtain ⟨D,hD,hm⟩ := h.toComputes.restrict (identify_sim i j k l)
  change Computes _ _ (test [i,j,k,l] 0 ∘ ρ) at hD
  rw [he] at hD
  have hd : 2 < D.length := Nat.lt_of_not_ge (fun e => equal_lower hs' (hD.cost.weaken e))
  have hg : Erased ρ g := .inr (.inr hq)
  change D.length + (deleted ρ (g::C)).length ≤ _ at hm
  rw [deleted_cons_yes hg,List.length_cons] at hm
  have := List.length_pos_of_mem hand
  omega

theorem equal_min (h : Minimum (inputs s) (test s 0) C) (hs : s.Nodup)
    (hl : s.length = 4) : 5 ≤ C.length := by
  cases C with
  | nil => have := needs_inputs h hs (by omega) (by omega); simp [hl] at this
  | cons g C =>
    by_cases hw : (g::C).length ≤ s.length
    · obtain ⟨i,j,d,hp,ht,ha⟩ := (test_live h hs (by omega)).orient hw
      have hd : d.length = 2 := by
        have := hp.length_eq
        simp only [List.length_cons] at this
        omega
      obtain ⟨k,l,rfl⟩ : ∃ k l, d = [k,l] := by
        match d with
        | [k,l] => exact ⟨k,l,rfl⟩
        | [] | [_] | _::_::_::_ => simp at hd
      rw [inputs_perm hp,test_perm hp] at h
      exact identify_lower h (hp.nodup_iff.mp hs) ht ha
    omega

end Mod4B2
