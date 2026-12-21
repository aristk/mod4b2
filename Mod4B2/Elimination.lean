import Mod4B2.Common

set_option autoImplicit false

namespace Mod4B2

/-!
# Five deletions and the unrestricted descent

We count the readers of Q and T in one list. A fixed reader
downstream of T must have a successor. If there are only two
deletions left in the list, that successor cannot also be a reader
of a fixed incoming signal.
-/

variable {S : Pool} {f u : Signal} {ρ : Input → Input}
variable {s d : List Nat} {r i j : Nat} {q t a b : Gate} {P R C : Program}

theorem Minimum.unique_when_two (h : Minimum S f R)
    (hl : (deleted ρ (P++R)).length ≤ 2) (hf : ¬ Fixed (f ∘ ρ))
    (ha : a ∈ R) (hx : Fixed (a.out ∘ ρ)) (hu : S u) (hv : Fixed (u ∘ ρ)) :
    Sole (P++R) u a := by
  have hd : a ∈ deleted ρ (P++R) :=
    mem_deleted.mpr ⟨List.mem_append_right _ ha,.inr (.inr hx)⟩
  have inc : ∀ {g}, g ∈ deleted ρ R → g ∈ deleted ρ (P++R) := by
    rw [deleted_append]
    exact fun {_} => List.mem_append_right _
  obtain ⟨b,hb,hr,hd'⟩ := h.fixed_reader ha hx hf
  have hn : a ≠ b := fun e => h.no_loop hb (e ▸ hr)
  have he : ∀ {g}, g ∈ deleted ρ (P++R) → g = a ∨ g = b :=
    fun {_} => at_most_two hl hd (inc hd') hn
  intro g hg hg'
  rcases he (mem_deleted.mpr ⟨hg,hv.reader hg'⟩) with e | e
  · exact e
  subst g
  have hne : u ≠ a.out := fun e => h.new_output ha (Free.of_mem (e ▸ hu))
  have hz := hv.through hx hne hg' hr
  obtain ⟨c,_,ht,hc⟩ := h.fixed_reader hb hz hf
  rcases he (inc hc) with e | e <;> subst c
  · exact False.elim (h.no_cycle hb ha hr ht)
  · exact False.elim (h.no_loop hb ht)

namespace PairCase

variable (h : PairCase s r i j q P t R)
include h

theorem q_reader : ∃ a ∈ P++R, a.Reads q.out := by
  have ho := not_unary_of_fixed (h.fix_q zero) (h.active_projection zero)
  obtain ⟨a,ha,hr⟩ := h.best.active ho
  refine ⟨a,?_,hr⟩
  rcases List.mem_append.mp ha with hm | hm
  · exact List.mem_append_left _ hm
  exact List.mem_append_right _ ((List.mem_cons.mp hm).resolve_left (fun e => h.no_q (e ▸ hr)))

theorem count_fixed (ht : Fixed (t.out ∘ flipPair i j u))
    (ha : a ∈ R) (hr : a.Reads t.out) (hx : Fixed (a.out ∘ flipPair i j u)) :
    3 ≤ (deleted (flipPair i j u) (P++R)).length := by
  by_cases hl : (deleted (flipPair i j u) (P++R)).length ≤ 2
  · have hs := h.at_t.rest.unique_when_two hl (h.active_projection u) ha hx
      (.inl (.inl (.inr rfl))) (h.fix_q u)
    have ht' := h.at_t.rest.unique_when_two hl (h.active_projection u) ha hx (.inr rfl) ht
    obtain ⟨g,hg,hg'⟩ := h.q_reader
    have hg'' := hs _ hg hg'
    subst g
    exact False.elim (h.not_common ha hg' hr hs (fun b hb => ht' b (List.mem_append_right _ hb)))
  omega

theorem count_fork (ht : Fixed (t.out ∘ flipPair i j u)) (hf : Fork R t.out) :
    3 ≤ (deleted (flipPair i j u) (P++R)).length := by
  by_cases hl : (deleted (flipPair i j u) (P++R)).length ≤ 2
  · obtain ⟨a,ha,b,hb,hn,har,hbr⟩ := hf
    obtain ⟨c,hc,hcr⟩ := h.q_reader
    have hq := h.fix_q u
    rcases at_most_two hl
      (mem_deleted.mpr ⟨List.mem_append_right _ ha,ht.reader har⟩)
      (mem_deleted.mpr ⟨List.mem_append_right _ hb,ht.reader hbr⟩) hn
      (mem_deleted.mpr ⟨hc,hq.reader hcr⟩) with e | e <;> subst c
    · exact h.count_fixed ht ha har (hq.through ht h.q_ne_t hcr har)
    · exact h.count_fixed ht hb hbr (hq.through ht h.q_ne_t hcr hbr)
  omega

theorem five (hp : s.Perm (i::j::d)) :
    ∃ D, Computes (inputs d) D (test d (r+3)) ∧ D.length + 5 ≤ (layout q P t R).length := by
  rcases h.late.terminal h.at_t (.inl (.inl (bit_mem h.first))) (.inl (.inl (bit_mem h.second)))
    h.free_pair h.ti h.parT h.not_t with hf | ⟨a,ha,hr,_,b,c,hb⟩
  · obtain ⟨u,D,ht,hD,hn⟩ := h.project hp false
    have hc := h.count_fork (u := u) ⟨false,ht⟩ hf
    refine ⟨D,hD,?_⟩
    simp only [layout,List.length_cons,List.length_append] at hn ⊢
    omega
  · obtain ⟨u,D,ht,hD,hn⟩ := h.project hp b
    have hc := h.count_fixed (u := u) ⟨b,ht⟩ ha hr ⟨c,fun x => hb _ (ht x)⟩
    refine ⟨D,hD,?_⟩
    simp only [layout,List.length_cons,List.length_append] at hn ⊢
    omega

end PairCase

theorem test_not_free (hs : s.Nodup) (hl : 4 ≤ s.length) (r : Nat) :
    ¬ Free (inputs s) (test s r) := by
  rintro ⟨w,rfl | ⟨i,hi,rfl⟩,p,hp⟩
  · exact test_nonconstant hs (by omega) r ⟨p false,hp⟩
  have he := List.perm_cons_erase hi
  have hn := List.length_erase_of_mem hi
  have hf : ¬ Fixed (test s r ∘ setBit i false) := by
    rw [single_restriction hs he]
    exact test_nonconstant (hs.erase i) (by omega) _
  exact not_unary_of_fixed (fixed_input _ _) hf ⟨p,hp⟩

theorem Minimum.repeat_input (h : Minimum (inputs s) (test s r) C)
    (hs : s.Nodup) (hl : 4 ≤ s.length) : ∃ i ∈ s, Fork C (bit i) := by
  cases C with
  | nil => exact False.elim (test_not_free hs hl r (by simpa using h.result))
  | cons g C =>
    obtain ⟨i,hi,j,hj,hn,hx,hy⟩ := h.head_bits
    obtain ⟨a,ha,hr⟩ := h.repeated hs hl hi hj hn hx hy
    have hne : g ≠ a := fun e => (List.nodup_cons.mp h.nodup).1 (e ▸ ha)
    rcases hr with h1 | h2
    · exact ⟨i,hi,g,List.mem_cons_self,a,List.mem_cons_of_mem _ ha,hne,.inl hx,h1⟩
    · exact ⟨j,hj,g,List.mem_cons_self,a,List.mem_cons_of_mem _ ha,hne,.inr hy,h2⟩

theorem Minimum.two (h : Minimum (inputs s) (test s r) C) (hs : s.Nodup)
    (hl : 4 ≤ s.length) (b : Bool) :
    ∃ d D, d.Nodup ∧ d.length + 1 = s.length ∧
      Computes (inputs d) D (test d (lowerResidue r b)) ∧ D.length + 2 ≤ C.length := by
  obtain ⟨i,hi,a,ha,g,hg,hn,h1,h2⟩ := h.repeat_input hs hl
  have hx := fixed_input i b
  have he : 2 ≤ (deleted (setBit i b) C).length :=
    length_two (mem_deleted.mpr ⟨ha,hx.reader h1⟩) (mem_deleted.mpr ⟨hg,hx.reader h2⟩) hn
  obtain ⟨D,hD,hm⟩ := fix_input h.toComputes hs hi b
  exact ⟨s.erase i,D,hs.erase _,by rw [List.length_erase_of_mem hi]; omega,hD,by omega⟩

/-- Eliminate three gates for one input, or five for an opposite pair. -/
theorem Minimum.descend (h : Minimum (inputs s) (test s r) C)
    (hs : s.Nodup) (hl : 5 ≤ s.length) :
    (∃ d b D, d.Nodup ∧ d.length + 1 = s.length ∧
      Computes (inputs d) D (test d (lowerResidue r b)) ∧ D.length + 3 ≤ C.length) ∨
    (∃ d D, d.Nodup ∧ d.length + 2 = s.length ∧
      Computes (inputs d) D (test d (r+3)) ∧ D.length + 5 ≤ C.length) := by
  by_cases hquiet : ∀ D, Minimum (inputs s) (test s r) D → Quiet s D
  · right
    cases C with
    | nil => exact False.elim (test_not_free hs (by omega) r (by simpa using h.result))
    | cons q C =>
      obtain ⟨i,j,P,t,R,hc,he⟩ := choose_pair h hs hl hquiet
      obtain ⟨d,hp⟩ := split_pair hc.first hc.second hc.ne
      obtain ⟨D,hD,hn⟩ := hc.five hp
      exact ⟨d,D,(hc.reduced hp).1,by simpa using hp.length_eq.symm,hD,he ▸ hn⟩
  left
  apply Classical.byContradiction
  intro hn
  apply hquiet
  intro B hB i hi b
  obtain ⟨D,hD,he⟩ := fix_input hB.toComputes hs hi b
  have hb := hB.optimal _ h.toComputes
  by_cases ht : 3 ≤ (deleted (setBit i b) B).length
  · exact False.elim (hn ⟨s.erase i,b,D,hs.erase _,
      by rw [List.length_erase_of_mem hi]; omega,hD,by omega⟩)
  omega

end Mod4B2
