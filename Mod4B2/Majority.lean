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

variable {i j k : Nat} {s : List Nat} {u v f : Signal}
variable {g a b c : Gate} {S : Pool} {C : Program}

/-- If both values of the last side input occur on rejected points, the gate
cannot accept two points with the same first input and opposite side inputs. -/
theorem Minimum.last_collision (hm : Minimum S f [c]) (ht : Takes c u v)
    (hh : ∀ t, ∃ z, f z = false ∧ v z = t) {x y : Input}
    (hx : f x = true) (hy : f y = true) (hu : u x = u y) (hv : v x ≠ v y) : False := by
  rcases hm.kind (by simp) ht.right with hp|⟨t,e,he⟩
  · obtain ⟨p,hp⟩ := ht.parity hp
    have hn : ¬ Fixed f := fun hf => hm.not_free (hf.free (hm.legal.1.mem ht.left))
    obtain ⟨o,ho⟩ := hm.final.reverse hn
    have eq : c.out x = c.out y := by rw [ho,ho,hx,hy]
    rw [hp,hp,hu] at eq
    exact hv (by simpa using eq)
  · obtain ⟨z,hz,hv'⟩ := hh t
    obtain ⟨o,ho⟩ := hm.final
    have one : ∀ t, ∃ w, f w = true ∧ v w = t :=
      bool_both hv ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    obtain ⟨w,hw,hw'⟩ := one t
    rw [ho,he _ hv'] at hz
    rw [ho,he _ hw'] at hw
    exact Bool.noConfusion (hz.symm.trans hw)

/-- A second read of q leaves at most one spare read for its two inputs.
So q is a parity and takes both values on heavy points. -/
private theorem repeated_heavy (hs : s.Nodup) (hl : s.length = 3)
    (hm : Minimum (inputs s) (atMostOne s) [g,a,b,c]) (hr : Repeated [g,a,b,c] g.out)
    (t : Bool) : ∃ z, atMostOne s z = false ∧ g.out z = t := by
  have hv := (lowWeight_rows hs true).vital hl
  obtain ⟨i,j,d,hp,ht,ha⟩ := hm.orient hs (fun _ hi => hv.used hm hi)
    (.inr ⟨by simp [hl],hr⟩)
  have := hp.length_eq
  simp only [List.length_cons] at this
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
  have hs' := hp.nodup_iff.mp hs
  rw [inputs_perm hp,atMostOne,lowWeight_perm hp] at hm
  obtain ⟨p,he⟩ := hm.single_side ht ha (lowWeight_side hs' true)
  let r := !(t ^^ p)
  refine ⟨triple i j k r true true,atMostOne_heavy ?_,?_⟩
  · rw [hp.countP_eq,triple_count hs']
    simp
  · rw [he,(triple_bits hs' _ _ _).1,(triple_bits hs' _ _ _).2.1]
    simp [r]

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
  exact h.no_pair (Binary.parallel (h.sensitive_gate hl h1).1.binary
    (h.sensitive_gate hm.rest.legal.1 h2).1.binary hb)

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
    hm.rest.rest.rest.not_fixed_arg hr.right ⟨false,fun z => by rw [e]; rfl⟩
  have hread : b.Reads a.out := by
    obtain ⟨d,hd,hd'⟩ := hm.rest.active (hm.rest.rest.not_unary (.inr rfl))
    simp at hd
    rcases hd with rfl|rfl
    · exact hd'
    have e := (hr.cases hd').resolve_right (Ne.symm hv')
    exact False.elim (hm.rest.rest.fresh (Free.of_mem (.inr e.symm)))
  obtain ⟨u,hu,ht,hu'⟩ := hm.rest.rest.other_side hread
  obtain ⟨ht',hd⟩ := h.sensitive_gate hm.rest.legal.1 ha
  have huv := (hm.rest.rest.unshared ht hb).2.symm
  have hv'early := hv.resolve_right hv'
  obtain ⟨x,hx,y,hy,he,hne⟩ := h.collisions (hu.resolve_right hu') hv'early hd
    (fun h1 h2 => (ht'.binary.parallel h1 ht.binary).parallel h2 hb) huv hv0
  apply hm.rest.rest.rest.last_collision hr (h.heavy_values hv'early hv0 ?_)
    (atMostOne_light (by simp [unit_weight h.names hx]))
    (atMostOne_light (by simp [unit_weight h.names hy]))
    (ht.binary.agree (ha.same h.names hx hy) he) hne
  intro e
  apply repeated_heavy h.names rfl hm
  exact (ht'.left.repeat (C := [b,c]) ⟨c,by simp,e ▸ hr.right⟩).cons g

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
