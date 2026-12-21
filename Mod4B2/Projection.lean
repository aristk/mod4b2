import Mod4B2.Pair

set_option autoImplicit false

namespace Mod4B2

/-!
# Projecting a pair of opposite inputs

The side input of T may depend on Q. Once Q has been fixed, the
prefix can be compiled without either primary input. Its surviving
signals then suffice to reconstruct both inputs and fix T at will.
-/

def flipPair (i j : Nat) (u : Signal) : Input → Input :=
  pair i j u (fun x => !(u x))

variable {s d : List Nat} {r i j k : Nat} {q t : Gate} {P R : Program} {u : Signal}

theorem drop_pair (hp : s.Perm (i::j::d)) {w : Signal}
    (hw : inputs s w) (hi : w ≠ bit i) (hj : w ≠ bit j) : inputs d w := by
  rw [inputs_perm hp] at hw
  rcases hw with rfl | ⟨k,hk,rfl⟩
  · exact .inl rfl
  rcases List.mem_cons.mp hk with rfl | hk
  · contradiction
  rcases List.mem_cons.mp hk with rfl | hk
  · contradiction
  exact bit_mem hk

theorem flip_sim (hs : s.Nodup) (hp : s.Perm (i::j::d)) (u : Signal) :
    Sim (flipPair i j u) (inputs d) (inputs d) := by
  have hn := hp.nodup_iff.mp hs
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  rintro w (rfl | ⟨k,hk,rfl⟩)
  · exact Free.of_mem (u := zero) (.inl rfl)
  have hi : k ≠ i := fun e => hn.1.2 (e ▸ hk)
  have hj : k ≠ j := fun e => hn.2.1 (e ▸ hk)
  exact ⟨bit k,bit_mem hk,id,fun x => pair_ne hi hj u (fun z => !u z) x⟩

namespace PairCase

variable (h : PairCase s r i j q P t R)
include h

theorem reduced (hp : s.Perm (i::j::d)) : d.Nodup ∧ 3 ≤ d.length := by
  have hl := hp.length_eq
  have hs := h.large
  simp only [List.length_cons] at hl
  exact ⟨(hp.nodup_iff.mp h.names).tail.tail,by omega⟩

theorem active_projection (u : Signal) : ¬ Fixed (test s r ∘ flipPair i j u) := by
  obtain ⟨d,hp⟩ := split_pair h.first h.second h.ne
  rw [flipPair,opposite h.names hp]
  exact test_nonconstant (h.reduced hp).1 (h.reduced hp).2 _

theorem q_value (u : Signal) (x : Input) :
    q.out (flipPair i j u x) = q.out (flipPair i j zero x) := by
  obtain ⟨p,hp⟩ := h.eval_q
  simp only [hp,flipPair,pair_left,pair_right h.ne,zero]
  cases u x <;> rfl

theorem fix_q (u : Signal) : Fixed (q.out ∘ flipPair i j u) := by
  obtain ⟨p,hp⟩ := h.eval_q
  exact ⟨true ^^ p,fun x => by
    simp only [Function.comp_apply,hp,flipPair,pair_left,pair_right h.ne]
    cases u x <;> rfl⟩

theorem prefix_value (u : Signal) (x : Input) :
    ∀ w, before s q P w → ¬ (w = bit i ∨ w = bit j) →
      w (flipPair i j u x) = w (flipPair i j zero x) := by
  apply h.prefix_legal.propagate
    (fun w => ¬ (w = bit i ∨ w = bit j) → w (flipPair i j u x) = w (flipPair i j zero x))
  · rintro w (hw|rfl) hn
    · exact agree_pair_inputs w hw hn
    · exact h.q_value u x
  · intro a ha hl hr _
    exact op_congr a.op
      (hl (by rintro (e|e); exact h.noi a ha (.inl e); exact h.noj a ha (.inl e)))
      (hr (by rintro (e|e); exact h.noi a ha (.inr e); exact h.noj a ha (.inr e)))

theorem force (b : Bool) :
    ∃ u w p, before s q P w ∧ w ≠ bit i ∧ w ≠ bit j ∧
      (∀ x, u x = ((w (flipPair i j u x) ^^ p) ^^ b)) ∧
      (∀ x, t.out (flipPair i j u x) = b) := by
  obtain ⟨w,p,hw,hi,hj,_,he⟩ := h.side
  let u := fun x => ((w (flipPair i j zero x) ^^ p) ^^ b)
  have hu : ∀ x, u x = ((w (flipPair i j u x) ^^ p) ^^ b) := fun x => by
    rw [h.prefix_value u x w hw (not_or.mpr ⟨hi,hj⟩)]
  refine ⟨u,w,p,hw,hi,hj,hu,?_⟩
  intro x
  have hl : flipPair i j u x i = u x := pair_left _ _ _ _ _
  rw [he,hl,hu x]
  cases w (flipPair i j u x) <;> cases p <;> cases b <;> rfl

theorem not_t : ¬ Unary t.out (test s r) := by
  obtain ⟨u,_,_,_,_,_,_,he⟩ := h.force false
  exact not_unary_of_fixed ⟨false,he⟩ (h.active_projection u)

theorem prepare (hp : s.Perm (i::j::d)) (u : Signal) :
    ∃ D, Legal (inputs d) D ∧ D.length + (deleted (flipPair i j u) P).length ≤ P.length ∧
      ∀ w, before s q P w → w ≠ bit i → w ≠ bit j →
        Free (reach (inputs d) D) (w ∘ flipPair i j u) := by
  have hl : Legal (put (inputs d) q.out) P := by
    apply h.prefix_legal.replace
    rintro a ha v hr (hv|rfl)
    · exact .inl (drop_pair hp hv (fun e => h.noi a ha (e ▸ hr))
        (fun e => h.noj a ha (e ▸ hr)))
    · exact .inr rfl
  have hsim := (flip_sim h.names hp u).put ((h.fix_q u).free (u := zero) (.inl rfl))
  obtain ⟨D,hD,hn,hs⟩ := hl.compile hsim
  refine ⟨D,hD,hn,?_⟩
  rintro w ((hw | hw) | hw) hi hj
  · exact hs _ (.inl (.inl (drop_pair hp hw hi hj)))
  · exact hs _ (.inl (.inr hw))
  · exact hs _ (.inr hw)

/-- The deletion count omits Q and T, which are always removed. -/
theorem project (hp : s.Perm (i::j::d)) (b : Bool) :
    ∃ u D, (∀ x, t.out (flipPair i j u x) = b) ∧
      Computes (inputs d) D (test d (r+3)) ∧
      D.length + (deleted (flipPair i j u) (P ++ R)).length ≤ (P ++ R).length := by
  obtain ⟨u,w,p,hw,hi,hj,hu,ht⟩ := h.force b
  obtain ⟨D,hD,hn,hs⟩ := h.prepare hp u
  have hw' := hs w hw hi hj
  have hs' : Sim (flipPair i j u) (before s q P) (reach (inputs d) D) := by
    intro v hv
    by_cases h1 : v = bit i
    · subst v
      exact hw'.unary (fun a => (a ^^ p) ^^ b) fun x => (pair_left _ _ u (fun z => !u z) x).trans (hu x)
    by_cases h2 : v = bit j
    · subst v
      exact hw'.unary (fun a => !((a ^^ p) ^^ b)) fun x =>
        (pair_right h.ne u (fun z => !u z) x).trans (congrArg Bool.not (hu x))
    exact hs v hv h1 h2
  have ht' : Fixed (t.out ∘ flipPair i j u) := ⟨b,ht⟩
  have hsim := hs'.put (ht'.free (u := zero) (.inl (.inl rfl)))
  obtain ⟨E,hE,hm⟩ := h.at_t.rest.toComputes.restrict hsim
  have he : test s r ∘ flipPair i j u = test d (r+3) := opposite h.names hp r u
  rw [he] at hE
  exact ⟨u,D++E,ht,Computes.prepend hD hE,by
    simp only [deleted_append,List.length_append]
    omega⟩

end PairCase
end Mod4B2
