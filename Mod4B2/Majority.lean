import Mod4B2.FirstGate

set_option autoImplicit false

namespace Mod4B2

/-!
# No fully sensitive wire in a four-gate majority circuit

The complement of majority is constant on the origin and the three
unit vectors. If one input to the final gate changes on all unit
vectors, the other does too. If instead such a signal reaches the
output through one more gate, two unit vectors collide at that gate.
-/

variable {i j k : Nat} {s : List Nat} {x y u v w f : Signal}
variable {g a b c : Gate} {S : Pool} {C : Program}

theorem Binary.parallel (hu : Binary x y u) (hv : Binary x y v) (hf : Binary u v f) :
    Binary x y f := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  obtain ⟨o,ho⟩ := hf
  exact ⟨fun a b => o (p a b) (q a b),fun z => by rw [ho,hp,hq]⟩

theorem Unary.reverse (hu : Unary u f) (hn : ¬ Fixed f) : Unary f u := by
  obtain ⟨o,ho⟩ := hu
  have he : o false ≠ o true := by
    intro e
    apply hn
    refine ⟨o false,fun z => ?_⟩
    rw [ho]
    cases u z <;> simp [e]
  refine ⟨fun b => decide (b = o true),fun x => ?_⟩
  rw [ho]
  cases u x <;> simp [he]

theorem Minimum.independent (h : Minimum S f [a,b]) (hv : Binary a.out v f) :
    ¬ a.Reads v := by
  obtain ⟨h1,h2⟩ := h.unshared (.inl ⟨rfl,rfl⟩) hv
  exact fun hr => hr.elim (Ne.symm h1) (Ne.symm h2)

theorem Minimum.other_side (h : Minimum S f [a,b]) (hr : a.Reads x) :
    ∃ y, S y ∧ Takes a x y ∧ Binary x y a.out := by
  obtain ⟨y,ht⟩ := hr.split
  have hm : S y := by
    rcases ht with ⟨_,e⟩|⟨e,_⟩
    · exact e ▸ h.legal.1.2
    · exact e ▸ h.legal.1.1
  exact ⟨y,hm,ht,Takes.binary ht⟩

namespace FirstGate

variable (h : FirstGate i j k g.out)
include h

theorem last_not_both (hm : Minimum (inputs [i,j,k]) (atMostOne [i,j,k]) [g,a,b,c])
    (hu : put (early i j k g.out) a.out v) (hb : Binary b.out v (atMostOne [i,j,k]))
    (h1 : FullChange [i,j,k] b.out) (h2 : FullChange [i,j,k] v) : False := by
  rcases hu with hu|rfl
  · exact h.not_early hu h2
  have ha := hm.rest.rest.independent hb
  have hl : b.Ready (early i j k g.out) :=
    ⟨hm.rest.rest.legal.1.1.resolve_right (fun e => ha (.inl e)),
     hm.rest.rest.legal.1.2.resolve_right (fun e => ha (.inr e))⟩
  exact h.no_pair (Binary.parallel (h.sensitive_gate hl h1).1
    (h.sensitive_gate hm.rest.legal.1 h2).1 hb)

theorem before_last (hm : Minimum (inputs [i,j,k]) (atMostOne [i,j,k]) [g,a,b,c])
    (hu : put (early i j k g.out) a.out v) (hb : Binary b.out v (atMostOne [i,j,k])) :
    ¬ FullChange [i,j,k] b.out ∧ ¬ FullChange [i,j,k] v := by
  have hl : Legal (inputs [i,j,k]) [g,a,b] := (legal_append.mp
    (show Legal _ ([g,a,b] ++ [c]) from hm.legal)).1
  have hw : reach (inputs [i,j,k]) [g,a,b] v := by
    rw [reach_cons,reach_cons,reach_cons,reach_nil]
    exact .inl hu
  have ht : reach (inputs [i,j,k]) [g,a,b] b.out := in_reach (by simp)
  constructor
  · intro h1
    exact h.last_not_both hm hu hb h1 (other_changes hb hl ht hw h.names rfl (by simp) h1)
  · intro h2
    exact h.last_not_both hm hu hb
      (other_changes hb.swap hl hw ht h.names rfl (by simp) h2) h2

theorem second (hm : Minimum (inputs [i,j,k]) (atMostOne [i,j,k]) [g,a,b,c]) :
    ¬ FullChange [i,j,k] a.out := by
  intro ha
  obtain ⟨v,hv,hr,hb⟩ := hm.rest.rest.last_side
  have hv' : v ≠ a.out := fun e => (h.before_last hm hv hb).2 (e.symm ▸ ha)
  have hv0 : v ≠ zero := fun e =>
    hm.rest.rest.rest.not_fixed_arg hr ⟨false,fun z => by rw [e]; rfl⟩
  have hread : b.Reads a.out := by
    obtain ⟨d,hd,hd'⟩ := hm.rest.active (hm.rest.rest.not_unary (.inr rfl))
    have hc : ¬ c.Reads a.out := by
      obtain ⟨w,hw,_,hcases⟩ := hm.rest.rest.last_reads.other_input
      have hne : a.out ≠ b.out := fun e =>
        hm.rest.rest.fresh (Free.of_mem (.inr e.symm))
      intro hrd
      have he := (hcases _ hrd).resolve_left hne
      rcases hcases _ hr with e|e
      · exact hm.rest.rest.fresh (Free.of_mem (e ▸ hv))
      · exact hv' (e.trans he.symm)
    simp at hd
    rcases hd with rfl|rfl
    · exact hd'
    · contradiction
  obtain ⟨u,hu,ht,he⟩ := hm.rest.rest.other_side hread
  have hu' : u ≠ a.out := by
    intro e
    apply hm.rest.rest.distinct
    rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2,e]
  obtain ⟨ht',hd⟩ := h.sensitive_gate hm.rest.legal.1 ha
  exact h.indirect ha ht' hd (hu.resolve_right hu') (hv.resolve_right hv')
    (hm.rest.rest.unshared ht hb).2.symm hv0 he hb
    (hm.rest.rest.rest.not_unary (.inr rfl))

theorem no_change (hm : Minimum (inputs [i,j,k]) (atMostOne [i,j,k]) [g,a,b,c])
    (hu : reach (inputs [i,j,k]) [g,a,b,c] u) : ¬ FullChange [i,j,k] u := by
  obtain ⟨v,hv,_,hb⟩ := hm.rest.rest.last_side
  rw [reach_cons,reach_cons,reach_cons,reach_cons,reach_nil] at hu
  rcases hu with ((hu|rfl)|rfl)|rfl
  · exact h.not_early hu
  · exact h.second hm
  · exact (h.before_last hm hv hb).1
  intro hc
  have hn : ¬ Fixed (atMostOne [i,j,k]) := fun he =>
    hm.not_free (he.free (u := zero) (.inl rfl))
  have ht := hc.source (hm.rest.rest.rest.final.reverse hn)
  have he := ht.at_unit h.names (i := i) (by simp)
  exact he ((atMostOne_light (by simp [unit_weight h.names (i := i) (by simp)])).trans
    (atMostOne_light (by simp)).symm)

end FirstGate

/-- A circuit for the complement of three-bit majority that also
provides a fully sensitive signal has at least five gates. -/
theorem joint_lower (hs : s.Nodup) (hl : s.length = 3)
    (hc : Computes (inputs s) C (atMostOne s)) (hu : Free (reach (inputs s) C) u)
    (hf : FullChange s u) : 5 ≤ C.length := by
  have four := four_gates (h := true) hs hl hc
  by_cases hn : C.length = 4
  · have hm : Minimum (inputs s) (atMostOne s) C := ⟨hc,fun D hD =>
      hn.symm ▸ four_gates (h := true) hs hl hD⟩
    obtain ⟨g,a,b,c,rfl⟩ : ∃ g a b c, C = [g,a,b,c] := by
      match C with
      | [g,a,b,c] => exact ⟨g,a,b,c,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hn
    obtain ⟨i,hi,j,hj,hij,hx,hy⟩ := hm.head_bits
    obtain ⟨d,hp⟩ := split_pair hi hj hij
    have hd := hp.length_eq
    simp only [List.length_cons] at hd
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
    have hq : FirstGate i j k g.out :=
      ⟨hp.nodup_iff.mp hs,Takes.binary (.inl ⟨hx,hy⟩)⟩
    obtain ⟨v,hv,he⟩ := hu
    have ht := hf.source he
    rw [inputs_perm hp] at hv hm
    rw [atMostOne,lowWeight_perm hp] at hm
    unfold FullChange at ht
    simp only [hp.countP_eq] at ht
    exact False.elim (hq.no_change hm hv ht)
  omega

end Mod4B2
