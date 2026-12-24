import Mod4B2.Projection

set_option autoImplicit false

namespace Mod4B2

/-!
# Two signals with just one common reader

On a face where the target is XOR, flipping the repeated input
flips both Q and T. A parity reader hides every such flip. For an
AND reader choose a diagonal on which each endpoint is blocked.
-/

def point (i j : Nat) (z : Input) (x y : Bool) : Input :=
  pair i j (fun _ => x) (fun _ => y) z

variable {s : List Nat} {r i j : Nat} {q t a : Gate} {P R : Program}

namespace PairCase

variable (h : PairCase s r i j q P t R)
include h

theorem q_ne_t : q.out ≠ t.out :=
  fun e => h.at_t.fresh (Free.of_mem (.inl (.inr e.symm)))

theorem no_more_i : Avoids R (bit i) := by
  have hn := List.nodup_cons.mp h.best.nodup
  have ht : t ∈ P ++ t::R := List.mem_append_right _ List.mem_cons_self
  have hqt : q ≠ t := fun e => hn.1 (e ▸ ht)
  intro a ha hr
  have hm := List.mem_append_right P (List.mem_cons_of_mem t ha)
  rcases h.quiet.two h.first List.mem_cons_self (List.mem_cons_of_mem _ ht)
    hqt h.qi h.ti (List.mem_cons_of_mem _ hm) hr with rfl | rfl
  · exact hn.1 hm
  · exact (List.nodup_cons.mp h.at_t.nodup).1 ha

theorem unchanged (hno : Avoids P q.out) (z : Input) (x y x' y' : Bool) :
    ∀ w, before s q P w → ¬ (w = bit i ∨ w = bit j ∨ w = q.out) →
      w (point i j z x y) = w (point i j z x' y') := by
  apply h.prefix_legal.propagate (fun w => ¬ (w = bit i ∨ w = bit j ∨ w = q.out) →
    w (point i j z x y) = w (point i j z x' y'))
  · rintro w (hw|rfl) hn
    · exact agree_pair_inputs w hw (fun e => hn (e.imp_right Or.inl))
    · exact False.elim (hn (.inr (.inr rfl)))
  · intro b hb hl hr _
    have hv : ∀ v, b.Reads v → ¬ (v = bit i ∨ v = bit j ∨ v = q.out) := by
      rintro v hv (rfl | rfl | rfl)
      · exact h.noi b hb hv
      · exact h.noj b hb hv
      · exact hno b hb hv
    exact op_congr b.op (hl (hv _ (.inl rfl))) (hr (hv _ (.inr rfl)))

theorem distinguishes : ∃ z, ∀ x y, test s r (point i j z x y) ≠
    test s r (point i j z (!x) y) := by
  obtain ⟨d,hp⟩ := split_pair h.first h.second h.ne
  obtain ⟨hd,hl⟩ := h.reduced hp
  obtain ⟨z,hz⟩ := realize_count hd (k := (r+3)%4) (by omega)
  refine ⟨z,fun x y => ?_⟩
  simp only [point,pair_test h.names hp,hz]
  have hit (u : Bool) : ((r+3)%4+y.toNat+u.toNat)%4 = r%4 ↔ (y ^^ u) = true := by
    rw [← bit_sum_one]
    have := y.toNat_le
    have := u.toNat_le
    omega
  simp only [hit,Bool.xor_not]
  simp

theorem can_set (hno : Avoids P q.out) (z : Input) (c d : Bool) :
    ∃ x y, q.out (point i j z x y) = c ∧ q.out (point i j z (!x) y) = !c ∧
      t.out (point i j z x y) = d ∧ t.out (point i j z (!x) y) = !d := by
  obtain ⟨p,hp⟩ := h.eval_q
  obtain ⟨w,b,hw,hi,hj,hq,he⟩ := h.side
  let v := w (point i j z false false)
  have ht : ∀ x y, t.out (point i j z x y) = ((x ^^ v) ^^ b) := by
    intro x y
    rw [he,h.unchanged hno z x y false false w hw (by simp [hi,hj,hq])]
    simp only [point,pair_left,v]
  have hq' : ∀ x y, q.out (point i j z x y) = ((x ^^ y) ^^ p) := by
    intro x y
    simp only [hp,point,pair_left,pair_right h.ne]
  let x := (d ^^ b) ^^ v
  let y := (c ^^ p) ^^ x
  have hc : ((x ^^ y) ^^ p) = c := by rw [Bool.xor_comm x]; simp [y]
  have hd : ((x ^^ v) ^^ b) = d := by simp [x]
  exact ⟨x,y,by rw [hq',hc],by rw [hq',Bool.not_xor,Bool.not_xor,hc],
    by rw [ht,hd],by rw [ht,Bool.not_xor,Bool.not_xor,hd]⟩

theorem same_after (hno : Avoids P q.out)
    (hq : Sole R q.out a) (ht : Sole R t.out a) (z : Input) (x y : Bool)
    (ha : a.out (point i j z x y) = a.out (point i j z (!x) y)) :
    test s r (point i j z x y) = test s r (point i j z (!x) y) := by
  apply h.at_t.rest.toComputes.agree (fun w => w = bit i ∨ w = q.out ∨ w = t.out)
  · rintro w (hw|rfl) hn
    · by_cases ej : w = bit j
      · subst w
        simp only [point,bit,pair_right h.ne]
      apply h.unchanged hno _ _ _ _ _ w hw
      rintro (e|e|e)
      · exact hn (.inl e)
      · exact ej e
      · exact hn (.inr (.inl e))
    · exact False.elim (hn (.inr (.inr rfl)))
  · intro g hg hl hr _
    by_cases e : g = a
    · exact e.symm ▸ ha
    have hv : ∀ v, g.Reads v → ¬ (v = bit i ∨ v = q.out ∨ v = t.out) := by
      rintro v hv (rfl | rfl | rfl)
      · exact h.no_more_i g hg hv
      · exact e (hq g hg hv)
      · exact e (ht g hg hv)
    exact op_congr g.op (hl (hv _ (.inl rfl))) (hr (hv _ (.inr rfl)))
  · rintro w (rfl | rfl | rfl)
    · exact h.best.not_unary (bit_mem h.first)
    · exact h.at_t.not_unary (.inl (.inr rfl))
    · exact h.not_t

theorem not_common (ha : a ∈ R) (hq : a.Reads q.out) (ht : a.Reads t.out)
    (hs : Sole (P++R) q.out a) (hu : Sole R t.out a) : False := by
  have hno : Avoids P q.out := by
    intro g hg hr
    have e := hs g (List.mem_append_left _ hg) hr
    subst g
    have hn := (List.nodup_append.mp h.best.rest.nodup).2.2
    exact hn _ hg _ (List.mem_cons_of_mem _ ha) rfl
  have hs' : Sole R q.out a := fun g hg => hs g (List.mem_append_right _ hg)
  obtain ⟨z,hz⟩ := h.distinguishes
  by_cases hp : a.Parity
  · obtain ⟨_,he⟩ := (Takes.two hq ht h.q_ne_t).parity hp
    obtain ⟨x,y,h1,h2,h3,h4⟩ := h.can_set hno z false false
    apply hz x y
    apply h.same_after hno hs' hu
    rw [he,he,h1,h2,h3,h4]
    rfl
  obtain ⟨c,_,hc⟩ := (h.at_t.rest.kind ha hq).resolve_left hp
  obtain ⟨d,_,hd⟩ := (h.at_t.rest.kind ha ht).resolve_left hp
  obtain ⟨_,_,hq',_,ht',_⟩ := h.can_set hno z c d
  obtain ⟨x,y,h1,_,_,h2⟩ := h.can_set hno z c (!d)
  rw [Bool.not_not] at h2
  apply hz x y
  apply h.same_after hno hs' hu
  rw [hc _ h1,hd _ h2,← hc _ hq',hd _ ht']

end PairCase
end Mod4B2
