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

/-- No earlier signal can separate the unit vectors from the heavy points.
Its value at zero would make it compute either exactly one or at most one. -/
theorem Legal.overlap (hc : Legal (inputs s) C) (hu : reach (inputs s) C u)
    (hs : s.Nodup) (hl : s.length = 3) (hn : C.length < 4) :
    ∃ x y, s.countP x = 1 ∧ 2 ≤ s.countP y ∧ u x = u y := by
  apply Classical.byContradiction
  intro h
  obtain ⟨a,ha⟩ := realize_count hs (k := 1) (by omega)
  obtain ⟨b,hb⟩ := realize_count hs (k := 2) (by omega)
  have different (x y) (hx : s.countP x = 1) (hy : 2 ≤ s.countP y) : u x ≠ u y :=
    fun e => h ⟨x,y,hx,hy,e⟩
  apply Nat.not_le_of_lt hn
  apply four_gates (h := decide (u blank = u a)) hs hl
  refine ⟨hc,u,hu,fun t => decide (t = u a),?_⟩
  intro x
  by_cases h0 : s.countP x = 0
  · simp [lowWeight,h0,hc.at_blank hu x h0]
  by_cases h1 : s.countP x = 1
  · have he := bool_eq_of_ne (different x b h1 (Nat.le_of_eq hb.symm)) (different a b ha (Nat.le_of_eq hb.symm))
    simp [lowWeight,h1,he]
  · have he := Ne.symm (different a x ha (by omega))
    simp [lowWeight,h0,h1,he]

/-- If one input of the last gate changes on all units, so does the other. -/
theorem other_changes (hb : Binary u v (atMostOne s)) (hc : Legal (inputs s) C)
    (hu : reach (inputs s) C u) (hv : reach (inputs s) C v)
    (hs : s.Nodup) (hl : s.length = 3) (hn : C.length < 4)
    (hf : FullChange s u) : FullChange s v := by
  obtain ⟨x,y,hx,hy,eu⟩ := hc.overlap hu hs hl hn
  obtain ⟨a,b,ha,hb',ev⟩ := hc.overlap hv hs hl hn
  obtain ⟨o,ho⟩ := hb
  intro z hz ez
  have h0 := (ho blank).symm.trans (atMostOne_light (by simp))
  have hz' := (ho z).symm.trans (atMostOne_light (by omega))
  rw [ez] at hz'
  have row : ∀ t, o t (v blank) = true := bool_both (hf z hz) hz' h0
  have heavy (w) (hw : 2 ≤ s.countP w) : v w ≠ v blank := by
    intro e
    have := atMostOne_heavy hw
    rw [ho,e,row] at this
    contradiction
  have same := bool_eq_of_ne (hf a ha) (hf x hx)
  have eq := atMostOne_light (s := s) (x := a) (by omega)
  rw [ho,same,eu,ev,bool_eq_of_ne (heavy b hb') (heavy y hy),← ho,atMostOne_heavy hy] at eq
  contradiction

end Mod4B2
