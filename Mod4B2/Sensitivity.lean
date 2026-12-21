import Mod4B2.Three

set_option autoImplicit false

namespace Mod4B2

/-!
# Sensitivity at the all-zero input

An internal signal of a minimum three-input majority circuit cannot
change on all three unit vectors. We work with the complement of
majority, which accepts the origin and the three unit vectors.
-/

/-- A signal changes at every unit vector, starting at zero. -/
def FullChange (s : List Nat) (u : Signal) : Prop :=
  ∀ x, s.countP x = 1 → u x ≠ u blank

theorem bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  rcases two_values a b c with h|h|h
  · exact h
  · contradiction
  · contradiction

theorem bool_ne_iff_not {a b : Bool} : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem bool_both {p : Bool → Prop} {a b : Bool} (hn : a ≠ b) (ha : p a) (hb : p b) :
    ∀ c, p c := by
  intro c
  rcases two_values c a b with h|h|h
  · exact h ▸ ha
  · exact h ▸ hb
  · contradiction

variable {s : List Nat} {i j k : Nat} {u v w f : Signal} {C : Program}

@[simp] theorem blank_count (s : List Nat) : s.countP blank = 0 :=
  List.countP_eq_zero.mpr fun _ _ => by simp [blank]

@[simp] theorem unit_own (i : Nat) : unitAt i i = true := setBit_eq _ _ _

theorem unit_other (h : i ≠ j) : unitAt j i = false := setBit_ne h _ _

theorem unit_weight (hs : s.Nodup) (hi : i ∈ s) : s.countP (unitAt i) = 1 := by
  have hp := List.perm_cons_erase hi
  rw [hp.countP_eq,unitAt,List.countP_cons_of_pos (setBit_eq _ _ _),
    setBit_count (List.nodup_cons.mp (hp.nodup_iff.mp hs)).1,blank_count]

theorem FullChange.at_unit (h : FullChange s u) (hs : s.Nodup) (hi : i ∈ s) :
    u (unitAt i) ≠ u blank := h _ (unit_weight hs hi)

theorem FullChange.same (h : FullChange s u) (hs : s.Nodup) (hi : i ∈ s) (hj : j ∈ s) :
    u (unitAt i) = u (unitAt j) :=
  bool_eq_of_ne (h.at_unit hs hi) (h.at_unit hs hj)

theorem FullChange.source (hf : FullChange s f) (h : Unary u f) : FullChange s u := by
  obtain ⟨p,hp⟩ := h
  exact fun x hx he => hf x hx (by rw [hp,hp,he])

theorem Legal.at_blank (h : Legal (inputs s) C) (hu : reach (inputs s) C u)
    (x : Input) (hx : s.countP x = 0) : u x = u blank := by
  refine h.propagate (fun w => w x = w blank) ?_ ?_ u hu
  · rintro w (rfl|⟨a,ha,rfl⟩)
    · rfl
    · exact (Bool.not_eq_true _).mp (List.countP_eq_zero.mp hx _ ha)
  · exact fun g _ hl hr => op_congr g.op hl hr

theorem atMostOne_light {x : Input} (hx : s.countP x ≤ 1) : atMostOne s x = true :=
  (atMostOne_iff _ _).mpr hx

theorem atMostOne_heavy {x : Input} (hx : 2 ≤ s.countP x) : atMostOne s x = false := by
  cases h : atMostOne s x
  · rfl
  · have := (atMostOne_iff _ _).mp h
    omega

/-- If the final gate sees a fully sensitive signal on one side,
the other side must be fully sensitive as well. Otherwise a single
predecessor already computes one of the two four-gate predicates. -/
theorem other_changes (hb : Binary u v (atMostOne s)) (hc : Legal (inputs s) C)
    (hu : reach (inputs s) C u) (hv : reach (inputs s) C v)
    (hs : s.Nodup) (hl : s.length = 3) (hn : C.length < 4)
    (hf : FullChange s u) : FullChange s v := by
  obtain ⟨o,ho⟩ := hb
  intro x hx ex
  have ux := hf _ hx
  have h0 := (ho blank).symm.trans (atMostOne_light (by simp))
  have h1 := (ho x).symm.trans (atMostOne_light (by omega))
  rw [ex] at h1
  have ha : ∀ a, o a (v blank) = true := bool_both ux h1 h0
  have heavy : ∀ y, 2 ≤ s.countP y → v y ≠ v blank := by
    intro y hy he
    have := atMostOne_heavy hy
    rw [ho,he,ha] at this
    contradiction
  by_cases hv1 : ∀ y, s.countP y = 1 → v y = v blank
  · have hd : Computes (inputs s) C (lowWeight s true) := by
      refine ⟨hc,v,hv,fun b => decide (b = v blank),?_⟩
      intro y
      change atMostOne s y = _
      apply Bool.eq_iff_iff.mpr
      rw [atMostOne_iff,decide_eq_true_eq]
      constructor
      · intro hh
        rcases Nat.eq_zero_or_pos (s.countP y) with hy|hy
        · exact hc.at_blank hv _ hy
        · exact hv1 _ (by omega)
      · exact fun e => Nat.le_of_not_gt fun hy => heavy y hy e
    exact Nat.not_le_of_lt hn (four_gates hs hl hd)
  have he : ∃ y, s.countP y = 1 ∧ v y ≠ v blank := by
    apply Classical.byContradiction
    intro hno
    exact hv1 fun y hy => Classical.byContradiction fun e => hno ⟨y,hy,e⟩
  obtain ⟨y,hy,ey⟩ := he
  have uy := bool_eq_of_ne (hf y hy) ux
  have ht := (ho y).symm.trans (atMostOne_light (by omega))
  rw [uy] at ht
  have hrow : ∀ b, o (u x) b = true := bool_both ey ht h1
  have hd : Computes (inputs s) C (lowWeight s false) := by
    refine ⟨hc,u,hu,fun a => decide (a = u x),?_⟩
    intro z
    apply Bool.eq_iff_iff.mpr
    simp only [lowWeight,Bool.false_and,Bool.or_false,decide_eq_true_eq]
    constructor
    · exact fun hz => bool_eq_of_ne (hf _ hz) ux
    · intro hz
      have hh := ho z
      rw [hz,hrow] at hh
      have hw := (atMostOne_iff _ _).mp hh
      have hne : s.countP z ≠ 0 := fun hzero => ux (hz.symm.trans (hc.at_blank hu _ hzero))
      omega
  exact Nat.not_le_of_lt hn (four_gates hs hl hd)

/-- If the second operand takes both values on rejected rows,
two accepted rows with the same first operand must also agree on
the second. Otherwise the second operand would be redundant. -/
theorem binary_uniform (hb : Binary u v f) (hn : ¬ Unary u f)
    (hh : ∀ b, ∃ z, f z = false ∧ v z = b) {x y : Input}
    (hx : f x = true) (hy : f y = true) (he : u x = u y) : v x = v y := by
  obtain ⟨o,ho⟩ := hb
  apply Classical.byContradiction
  intro hv
  rw [ho] at hx hy
  rw [← he] at hy
  have ha : ∀ b, o (u x) b = true := bool_both hv hx hy
  apply hn
  refine ⟨fun a => decide (a = u x),fun z => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,ho]
  constructor
  · intro h
    obtain ⟨w,hw,hw'⟩ := hh (v z)
    rw [ho,hw'] at hw
    have hu : u z ≠ u w := fun e => Bool.noConfusion (h.symm.trans ((congrArg (fun a =>
      o a (v z)) e).trans hw))
    exact bool_eq_of_ne hu (fun e => by rw [← e,ha] at hw; contradiction)
  · intro h
    rw [h,ha]

end Mod4B2
