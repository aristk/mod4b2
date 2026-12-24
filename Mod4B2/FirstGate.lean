import Mod4B2.Sensitivity

set_option autoImplicit false

namespace Mod4B2

/-!
# Information available just after the first gate on three inputs

Write q for a function of i and j, and k for the remaining variable.
Any fully sensitive signal formed by one more binary operation must
read q and k. Moreover q must change at both of its unit vectors.
-/

structure FirstGate (i j k : Nat) (q : Signal) : Prop where
  names : [i,j,k].Nodup
  pair : Binary (bit i) (bit j) q

def Distinguishes (i j : Nat) (q : Signal) : Prop :=
  q (unitAt i) ≠ q blank ∧ q (unitAt j) ≠ q blank

variable {i j k : Nat} {q t u v w : Signal} {g : Gate}

namespace FirstGate

variable (h : FirstGate i j k q)
include h

theorem distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hn := h.names
  simp at hn
  exact ⟨hn.1.1,hn.1.2,hn.2⟩

theorem agrees_k (hu : early i j k q u) (hn : u ≠ bit k) :
    u (unitAt k) = u blank := by
  obtain ⟨_,hi,hj⟩ := h.distinct
  rcases early_options hu with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact unit_other hi
  · exact unit_other hj
  · contradiction
  · exact h.pair.agree (unit_other hi) (unit_other hj)

theorem not_early (hu : early i j k q u) : ¬ FullChange [i,j,k] u := by
  intro hf
  by_cases e : u = bit k
  · subst u
    exact hf.at_unit h.names (i := i) (by simp) (unit_other h.distinct.2.1.symm)
  exact hf.at_unit h.names (i := k) (by simp) (h.agrees_k hu e)

theorem sensitive_source (hu : early i j k q u) (hb : Binary (bit k) u t)
    (ht : FullChange [i,j,k] t) : u = q ∧ Distinguishes i j q := by
  obtain ⟨hn,hi,hj⟩ := h.distinct
  have hai : u (unitAt i) ≠ u blank :=
    fun e => ht.at_unit h.names (by simp) (hb.agree (unit_other hi.symm) e)
  have haj : u (unitAt j) ≠ u blank :=
    fun e => ht.at_unit h.names (by simp) (hb.agree (unit_other hj.symm) e)
  have he : u = q := by
    rcases early_options hu with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (hai rfl)
    · exact False.elim (haj (unit_other hn))
    · exact False.elim (hai (unit_other hn.symm))
    · exact False.elim (hai (unit_other hi.symm))
    · rfl
  exact ⟨he,he ▸ And.intro hai haj⟩

theorem sensitive_gate (hg : g.Ready (early i j k q)) (ht : FullChange [i,j,k] g.out) :
    Takes g q (bit k) ∧ Distinguishes i j q := by
  have hr : g.Reads (bit k) := by
    apply Classical.byContradiction
    intro hn
    exact ht.at_unit h.names (i := k) (by simp) (op_congr g.op
      (h.agrees_k hg.1 fun e => hn (.inl e)) (h.agrees_k hg.2 fun e => hn (.inr e)))
  obtain ⟨u,hu⟩ := hr.split
  have hb : Takes g u (bit k) := hu.symm
  obtain ⟨rfl,hd⟩ := h.sensitive_source (hg.mem hb.left) hb.binary.swap ht
  exact ⟨hb,hd⟩

theorem no_pair : ¬ Binary q (bit k) (atMostOne [i,j,k]) := by
  obtain ⟨_,_,hq,hk,hne⟩ := (lowWeight_rows h.names true).collision h.names (.refl _) h.pair
  exact fun hb => hne (hb.agree hq hk)

omit h in
theorem from_pair (hu : early i j k q u) (hi : u ≠ bit i) (hj : u ≠ bit j) :
    Binary q (bit k) u := by
  rcases early_options hu with rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun _ _ => false,fun _ => rfl⟩
  · contradiction
  · contradiction
  · exact ⟨fun _ b => b,fun _ => rfl⟩
  · exact ⟨fun a _ => a,fun _ => rfl⟩

/-- Distinct side inputs give different partitions of the unit vectors.
The only exception, the pair q and k, cannot determine the result. -/
theorem collisions (hu : early i j k q u) (hv : early i j k q v)
    (hd : Distinguishes i j q)
    (hs : Binary q (bit k) u → Binary q (bit k) v → Binary q (bit k) (atMostOne [i,j,k]))
    (huv : u ≠ v) (hv0 : v ≠ zero) :
    ∃ a ∈ [i,j,k], ∃ b ∈ [i,j,k], u (unitAt a) = u (unitAt b) ∧ v (unitAt a) ≠ v (unitAt b) := by
  obtain ⟨hij,hik,hjk⟩ := h.distinct
  have hq : q (unitAt k) = q blank := h.pair.agree (unit_other hik) (unit_other hjk)
  by_cases hi : u = bit i
  · subst u
    refine ⟨j,by simp,k,by simp,(unit_other hij).trans (unit_other hik).symm,?_⟩
    rcases (early_options hv).resolve_left hv0 with rfl|rfl|rfl|rfl
    · contradiction
    · simp [bit,unit_other hjk]
    · simp [bit,unit_other hjk.symm]
    · rw [hq]
      exact hd.2
  by_cases hj : u = bit j
  · subst u
    refine ⟨i,by simp,k,by simp,(unit_other hij.symm).trans (unit_other hjk).symm,?_⟩
    rcases (early_options hv).resolve_left hv0 with rfl|rfl|rfl|rfl
    · simp [bit,unit_other hik]
    · contradiction
    · simp [bit,unit_other hik.symm]
    · rw [hq]
      exact hd.1
  refine ⟨i,by simp,j,by simp,?_,?_⟩
  · rcases early_options hu with rfl|rfl|rfl|rfl|rfl
    · rfl
    · contradiction
    · contradiction
    · exact (unit_other hik.symm).trans (unit_other hjk.symm).symm
    · exact bool_eq_of_ne hd.1 hd.2
  · have need : v = bit i ∨ v = bit j := by
      apply Classical.byContradiction
      intro hn
      exact h.no_pair (hs (from_pair hu hi hj)
        (from_pair hv (fun e => hn (.inl e)) (fun e => hn (.inr e))))
    rcases need with rfl|rfl
    · simp [bit,unit_other hij]
    · simp [bit,unit_other hij.symm]

theorem heavy_values (hv : early i j k q v) (hv0 : v ≠ zero)
    (hq : v = q → ∀ t, ∃ z, atMostOne [i,j,k] z = false ∧ q z = t)
    (t : Bool) : ∃ z, atMostOne [i,j,k] z = false ∧ v z = t := by
  rcases (early_options hv).resolve_left hv0 with rfl|rfl|rfl|rfl
  · exact ⟨triple i j k t true true,atMostOne_heavy (by
      rw [triple_count h.names]; simp), (triple_bits h.names _ _ _).1⟩
  · exact ⟨triple i j k true t true,atMostOne_heavy (by
      rw [triple_count h.names]; simp), (triple_bits h.names _ _ _).2.1⟩
  · exact ⟨triple i j k true true t,atMostOne_heavy (by
      rw [triple_count h.names]; simp), (triple_bits h.names _ _ _).2.2⟩
  · exact hq rfl t

end FirstGate
end Mod4B2
