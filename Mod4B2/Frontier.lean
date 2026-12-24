import Mod4B2.Single

set_option autoImplicit false

namespace Mod4B2

/-!
# Counting repeated reads

The two input ports of each gate and the final output give 2S + 1
positions. All n inputs and all S gate outputs occur at least once.
This leaves S + 1 − n positions for repeated reads.
-/

def Used (C : Program) (u : Signal) := ∃ a ∈ C, a.Reads u

variable {S : Pool} {f x y w : Signal} {g : Gate} {C : Program} {s : List Nat}

def ports : Program → List Signal
  | [] => []
  | g::C => g.left :: g.right :: ports C

theorem mem_ports : x ∈ ports C ↔ Used C x := by
  induction C with
  | nil => simp [ports,Used]
  | cons g C ih => simp [ports,ih,Used,Gate.Reads,eq_comm,or_assoc]

private theorem ports_length : (ports C).length = 2 * C.length := by
  induction C <;> simp [ports, *,Nat.mul_add,Nat.add_assoc]

open Classical in
def Repeated (C : Program) (x : Signal) : Prop := 2 ≤ (ports C).count x

theorem Gate.Reads.repeat (hr : g.Reads x) (hu : Used C x) : Repeated (g::C) x := by
  classical
  have := List.count_pos_iff.mpr (mem_ports.mpr hu)
  rcases hr with e|e <;> simp [Repeated,ports,List.count_cons,e] <;> omega

theorem Repeated.cons (h : Repeated C x) (g : Gate) : Repeated (g::C) x := by
  classical
  unfold Repeated at *
  simp only [ports,List.count_cons]
  omega

private theorem Minimum.outputs (h : Minimum S f C) : (C.map Gate.out).Nodup := by
  induction C generalizing S with
  | nil => simp
  | cons g C ih =>
    refine List.nodup_cons.mpr ⟨?_,ih h.rest⟩
    intro hm
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hm
    exact h.rest.new_output ha (Free.of_mem (.inr e))

theorem Minimum.extra_reads (h : Minimum (inputs s) f C) (hs : s.Nodup) (hne : C ≠ [])
    (hu : ∀ i ∈ s, Used C (bit i)) {L : List Signal} (hn : L.Nodup)
    (hr : ∀ w ∈ L, Repeated C w) : L.length + s.length ≤ C.length + 1 := by
  classical
  let wires := C.map Gate.out ++ s.map bit
  let slots := ports C ++ [(C.getLast hne).out]
  have hw : wires.Nodup := by
    refine List.nodup_append.mpr ⟨h.outputs,List.pairwise_map.mpr
      (List.Pairwise.imp (fun ne e => ne (bit_inj e)) hs),?_⟩
    intro u hu v hv e
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact h.new_output hg (Free.of_mem (e.symm ▸ bit_mem hi))
  have hm : ∀ w ∈ wires, w ∈ slots := by
    intro w hw
    rcases List.mem_append.mp hw with hg'|hi'
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hg'
      obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
      cases B with
      | nil => simp [slots]
      | cons a B =>
        obtain ⟨b,hb,hb'⟩ := h.tail.active (h.tail.rest.not_unary (.inr rfl))
        exact List.mem_append_left _ (mem_ports.mpr
          ⟨b,List.mem_append_right _ (List.mem_cons_of_mem _ hb),hb'⟩)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hi'
      exact List.mem_append_left _ (mem_ports.mpr (hu i hi))
  have bound : (wires ++ L).length ≤ slots.length := by
    apply length_of_counts
    intro w
    rw [List.count_append]
    by_cases hL : w ∈ L
    · have h2 := hr w hL
      unfold Repeated at h2
      have hL' := List.nodup_iff_count.mp hn w
      have := List.nodup_iff_count.mp hw w
      rw [List.count_append (l₁ := ports C)]
      omega
    rw [List.count_eq_zero_of_not_mem hL,Nat.add_zero]
    by_cases h1 : w ∈ wires
    · exact Nat.le_trans (List.nodup_iff_count.mp hw w) (List.count_pos_iff.mpr (hm w h1))
    simp [List.count_eq_zero_of_not_mem h1]
  simp only [wires,slots,List.length_append,List.length_map,ports_length,List.length_cons,
    List.length_nil] at bound
  omega

/-- With at most one spare read, one operand of the first gate is private.
A repeated read of the first output can account for one more position. -/
theorem Minimum.orient (h : Minimum (inputs s) f (g::C)) (hs : s.Nodup)
    (hu : ∀ i ∈ s, Used (g::C) (bit i))
    (hl : (g::C).length ≤ s.length ∨
      (g::C).length ≤ s.length + 1 ∧ Repeated (g::C) g.out) :
    ∃ i j d, s.Perm (i::j::d) ∧ Takes g (bit i) (bit j) ∧ Avoids C (bit j) := by
  obtain ⟨i,hi,j,hj,hn,hi',hj'⟩ := h.head_bits
  obtain ⟨d,hp⟩ := split_pair hi hj hn
  by_cases huj : Used C (bit j)
  · refine ⟨j,i,d,hp.trans (.swap _ _ _),.inr ⟨hi',hj'⟩,?_⟩
    intro a ha hr
    have ne : bit i ≠ bit j := fun e => hn (bit_inj e)
    have ri := (show g.Reads (bit i) from .inl hi').repeat (C := C) ⟨a,ha,hr⟩
    have rj := (show g.Reads (bit j) from .inr hj').repeat huj
    rcases hl with hl | ⟨hl,rg⟩
    · have := h.extra_reads hs (by simp) hu (L := [bit i,bit j]) (by simp [ne])
        (by simpa using And.intro ri rj)
      simp only [List.length_cons,List.length_nil] at this hl
      omega
    · have ni : bit i ≠ g.out := fun e => h.fresh (Free.of_mem (e ▸ bit_mem hi))
      have nj : bit j ≠ g.out := fun e => h.fresh (Free.of_mem (e ▸ bit_mem hj))
      have := h.extra_reads hs (by simp) hu (L := [bit i,bit j,g.out]) (by simp [ne,ni,nj])
        (by simpa using And.intro ri (And.intro rj rg))
      simp only [List.length_cons,List.length_nil] at this hl
      omega
  exact ⟨i,j,d,hp,.inl ⟨hi',hj'⟩,fun a ha hr => huj ⟨a,ha,hr⟩⟩

end Mod4B2
