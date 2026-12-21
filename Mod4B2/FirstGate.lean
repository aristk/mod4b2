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

abbrev early (i j k : Nat) (q : Signal) := put (inputs [i,j,k]) q

def Distinguishes (i j : Nat) (q : Signal) : Prop :=
  q (unitAt i) ≠ q blank ∧ q (unitAt j) ≠ q blank

variable {i j k : Nat} {q t u v w : Signal} {g : Gate}

theorem Binary.agree (h : Binary u v w) {x y : Input}
    (hu : u x = u y) (hv : v x = v y) : w x = w y := by
  obtain ⟨o,ho⟩ := h
  exact (ho x).trans ((op_congr o hu hv).trans (ho y).symm)

theorem early_options (h : early i j k q w) :
    w = zero ∨ w = bit i ∨ w = bit j ∨ w = bit k ∨ w = q := by
  rcases h with (rfl|⟨a,ha,rfl⟩)|rfl
  · exact .inl rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp
  · exact .inr (.inr (.inr (.inr rfl)))

namespace FirstGate

variable (h : FirstGate i j k q)
include h

theorem distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hn := h.names
  simp at hn
  exact ⟨hn.1.1,hn.1.2,hn.2⟩

theorem swap : FirstGate j i k q :=
  ⟨h.names.perm (.swap _ _ _),h.pair.swap⟩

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
    Binary q (bit k) g.out ∧ Distinguishes i j q := by
  have hr : g.Reads (bit k) := by
    apply Classical.byContradiction
    intro hn
    exact ht.at_unit h.names (i := k) (by simp) (op_congr g.op
      (h.agrees_k hg.1 fun e => hn (.inl e)) (h.agrees_k hg.2 fun e => hn (.inr e)))
  obtain ⟨u,hu,hb,_⟩ := hr.other_input
  obtain ⟨rfl,hd⟩ := h.sensitive_source (hg.mem hu) hb ht
  exact ⟨hb.swap,hd⟩

theorem no_pair : ¬ Binary q (bit k) (atMostOne [i,j,k]) := by
  intro hb
  obtain ⟨p,hp⟩ := h.pair
  obtain ⟨o,ho⟩ := hb
  let F : Ternary := fun a b c => decide (a.toNat + b.toNat + c.toNat ≤ 1)
  have hi : Irreducible F := by
    apply three_residuals false false true false true true true false false <;> decide
  apply hi p o
  intro a b c
  have he := ho (triple i j k a b c)
  obtain ⟨h1,h2,h3⟩ := triple_bits h.names a b c
  rw [hp,bit,bit,bit] at he
  simp only [h1,h2,h3] at he
  rw [← he]
  exact Bool.eq_iff_iff.mpr (by rw [atMostOne_iff,triple_count h.names]; simp [F])

end FirstGate

/-- If the data in q and k are supplemented by u and v, these four
signals must distinguish opposite answers. -/
def SeparatesMajority (i j k : Nat) (q u v : Signal) : Prop :=
  ∀ x y, q x = q y → x k = y k → u x = u y → v x = v y →
    atMostOne [i,j,k] x = atMostOne [i,j,k] y

namespace FirstGate

variable (h : FirstGate i j k q)
include h

theorem needs_raw (hu : early i j k q u) (hv : early i j k q v)
    (hs : SeparatesMajority i j k q u v) :
    u = bit i ∨ u = bit j ∨ v = bit i ∨ v = bit j := by
  apply Classical.byContradiction
  intro hn
  have he : ∀ x y, q x = q y → x k = y k →
      atMostOne [i,j,k] x = atMostOne [i,j,k] y := by
    intro x y heq hek
    have hu' : u = zero ∨ u = bit k ∨ u = q :=
      (early_options hu).imp_right fun hw => (hw.resolve_left (fun e => hn (.inl e))).resolve_left
        (fun e => hn (.inr (.inl e)))
    have hv' : v = zero ∨ v = bit k ∨ v = q :=
      (early_options hv).imp_right fun hw => (hw.resolve_left (fun e => hn (.inr (.inr (.inl e))))).resolve_left
        (fun e => hn (.inr (.inr (.inr e))))
    apply hs x y heq hek
    · rcases hu' with rfl|rfl|rfl
      · rfl
      · exact hek
      · exact heq
    · rcases hv' with rfl|rfl|rfl
      · rfl
      · exact hek
      · exact heq
  apply h.no_pair
  classical
  let pairValue := fun a b => ∃ z, q z = a ∧ z k = b ∧ atMostOne [i,j,k] z = true
  refine ⟨fun a b => decide (pairValue a b),fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun hx => ⟨x,rfl,rfl,hx⟩,fun ⟨z,hq,hk,hz⟩ => (he z x hq hk).symm.trans hz⟩

theorem collisions (hu : early i j k q u) (hv : early i j k q v)
    (hd : Distinguishes i j q) (hs : SeparatesMajority i j k q u v)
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
  · rcases ((h.needs_raw hu hv hs).resolve_left hi).resolve_left hj with rfl|rfl
    · simp [bit,unit_other hij]
    · simp [bit,unit_other hij.symm]

theorem heavy_pair (a b : Bool) (hc : a = true ∨ b = true) :
    atMostOne [i,j,k] (triple i j k a b true) = false := by
  apply atMostOne_heavy
  rw [triple_count h.names]
  rcases hc with rfl | rfl <;> simp

theorem heavy_q (hu : early i j k q u) (hne : u ≠ q) (hs : SeparatesMajority i j k q u q) (b : Bool) :
    ∃ z, atMostOne [i,j,k] z = false ∧ q z = b := by
  have eq : ∀ a d, q (triple i j k a d true) = q (triple i j k a d false) := by
    intro a d
    exact h.pair.agree
      ((triple_bits h.names _ _ _).1.trans (triple_bits h.names _ _ _).1.symm)
      ((triple_bits h.names _ _ _).2.1.trans (triple_bits h.names _ _ _).2.1.symm)
  have one : ∀ a d : Bool, a.toNat + d.toNat = 1 →
      u (triple i j k a d false) = u (triple i j k true true false) →
      q (triple i j k a d true) ≠ q (triple i j k true true true) := by
    intro a d hw he hq
    rw [eq,eq] at hq
    have hc := hs _ _ hq
      ((triple_bits h.names _ _ _).2.2.trans (triple_bits h.names _ _ _).2.2.symm) he hq
    have hx : atMostOne [i,j,k] (triple i j k a d false) = true :=
      atMostOne_light (by rw [triple_count h.names,hw]; decide)
    have hy : atMostOne [i,j,k] (triple i j k true true false) = false :=
      atMostOne_heavy (by rw [triple_count h.names]; decide)
    rw [hx,hy] at hc
    contradiction
  have get : ∃ a d, (a = true ∨ d = true) ∧
      q (triple i j k a d true) ≠ q (triple i j k true true true) := by
    rcases early_options hu with rfl|rfl|rfl|rfl|rfl
    · exact ⟨true,false,.inl rfl,one _ _ rfl rfl⟩
    · exact ⟨true,false,.inl rfl,one _ _ rfl
        ((triple_bits h.names _ _ _).1.trans (triple_bits h.names _ _ _).1.symm)⟩
    · exact ⟨false,true,.inr rfl,one _ _ rfl
        ((triple_bits h.names _ _ _).2.1.trans (triple_bits h.names _ _ _).2.1.symm)⟩
    · exact ⟨true,false,.inl rfl,one _ _ rfl
        ((triple_bits h.names _ _ _).2.2.trans (triple_bits h.names _ _ _).2.2.symm)⟩
    · contradiction
  obtain ⟨a,d,hw,hne⟩ := get
  exact bool_both (p := fun c => ∃ z, atMostOne [i,j,k] z = false ∧ q z = c) hne
    ⟨_,h.heavy_pair _ _ hw,rfl⟩ ⟨_,h.heavy_pair _ _ (.inl rfl),rfl⟩ b

theorem heavy_values (hu : early i j k q u) (hv : early i j k q v)
    (hs : SeparatesMajority i j k q u v) (huv : u ≠ v) (hv0 : v ≠ zero) (b : Bool) :
    ∃ z, atMostOne [i,j,k] z = false ∧ v z = b := by
  rcases (early_options hv).resolve_left hv0 with rfl|rfl|rfl|e
  · exact ⟨triple i j k b true true,h.heavy_pair _ _ (.inr rfl),(triple_bits h.names _ _ _).1⟩
  · exact ⟨triple i j k true b true,h.heavy_pair _ _ (.inl rfl),(triple_bits h.names _ _ _).2.1⟩
  · exact ⟨triple i j k true true b,atMostOne_heavy (by
      rw [triple_count h.names]; simp),(triple_bits h.names _ _ _).2.2⟩
  · subst v
    exact h.heavy_q hu huv hs b

theorem indirect (ht : FullChange [i,j,k] t) (ht' : Binary q (bit k) t)
    (hd : Distinguishes i j q) (hu : early i j k q u) (hv : early i j k q v)
    (huv : u ≠ v) (hv0 : v ≠ zero) (ha : Binary t u w)
    (hb : Binary w v (atMostOne [i,j,k])) (hn : ¬ Unary w (atMostOne [i,j,k])) : False := by
  have hs : SeparatesMajority i j k q u v :=
    fun _ _ h1 h2 h3 h4 => hb.agree (ha.agree (ht'.agree h1 h2) h3) h4
  obtain ⟨a,h1,b,h2,he,hne⟩ := h.collisions hu hv hd hs huv hv0
  have hw : w (unitAt a) = w (unitAt b) := ha.agree (ht.same h.names h1 h2) he
  apply hne
  exact binary_uniform hb hn (h.heavy_values hu hv hs huv hv0)
    (atMostOne_light (by simp [unit_weight h.names h1]))
    (atMostOne_light (by simp [unit_weight h.names h2])) hw

end FirstGate
end Mod4B2
