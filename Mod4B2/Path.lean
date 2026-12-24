import Mod4B2.Faces

set_option autoImplicit false

namespace Mod4B2

/-!
# A private path in a circuit of size at most 2n − 2

Follow each primary input to the first wire read twice. Before that
wire, two paths cannot meet by the XOR and NOR faces. Their first
branching wires must therefore be different.
-/

open Classical

noncomputable def nextWire (g : Gate) (u : Signal) := if g.Reads u then g.out else u

def Private (u : Signal) : Program → Prop
  | [] => True
  | g::C => (g.Reads u → Avoids C u) ∧ Private (nextWire g u) C

noncomputable def firstBranch (u : Signal) : Program → Signal
  | [] => u
  | g::C => if g.Reads u ∧ Used C u then u else firstBranch (nextWire g u) C

variable {i j : Nat} {s : List Nat} {S : Pool} {u v f : Signal} {g : Gate} {C : Program}

private theorem branch_repeated (h : ¬ Private u C) : Repeated C (firstBranch u C) := by
  induction C generalizing u with
  | nil => exact False.elim (h trivial)
  | cons g C ih =>
    rw [firstBranch]
    split
    · next ht => exact ht.1.repeat ht.2
    · next ht => exact (ih (u := nextWire g u)
        (fun hp => h ⟨fun hr a ha ha' => ht ⟨hr,a,ha,ha'⟩,hp⟩)).cons g

/-- A path cannot return to a different signal already available at the cut. -/
private theorem branch_old (hm : Minimum S f C) (hv : S v) (he : firstBranch u C = v) :
    u = v := by
  induction C generalizing S u with
  | nil => exact he
  | cons g C ih =>
    rw [firstBranch] at he
    split at he
    · exact he
    have e := ih hm.rest (.inl hv) he
    unfold nextWire at e
    split at e
    · exact False.elim (hm.fresh (Free.of_mem (e.symm ▸ hv)))
    · exact e

/-- Among the old signals still read, only u can depend on input i. -/
private structure Isolated (i : Nat) (u : Signal) (S : Pool) (C : Program) : Prop where
  mem : S u
  blind : ∀ w, S w → Used C w → w ≠ u → Blind i w

private theorem Isolated.start (hi : i ∈ s) : Isolated i (bit i) (inputs s) C := by
  refine ⟨bit_mem hi,?_⟩
  rintro w (rfl|⟨j,_,rfl⟩) _ hn
  · exact fun _ _ _ => rfl
  · exact fun _ _ he => he j (fun e => hn (congrArg bit e))

private theorem Isolated.next (h : Isolated i u S (g::C)) (hg : g.Ready S)
    (hn : ¬ (g.Reads u ∧ Used C u)) : Isolated i (nextWire g u) (put S g.out) C := by
  constructor
  · unfold nextWire
    split
    · exact .inr rfl
    · exact .inl h.mem
  rintro w (hw|rfl) hu ne
  · obtain ⟨a,ha,hr⟩ := hu
    apply h.blind w hw ⟨a,List.mem_cons_of_mem _ ha,hr⟩
    rintro rfl
    have hno : ¬ g.Reads w := fun hread => hn ⟨hread,a,ha,hr⟩
    exact ne (by simp [nextWire,hno])
  · have aux : ∀ w, g.Reads w → Blind i w := by
      intro w hr
      apply h.blind w (hg.mem hr) ⟨g,List.mem_cons_self,hr⟩
      rintro rfl
      exact ne (by simp [nextWire,hr])
    exact (aux _ (.inl rfl)).binary (aux _ (.inr rfl)) ⟨g.op,fun _ => rfl⟩

private theorem different_branches (hs : s.Nodup) (hl : 3 ≤ s.length)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hm : Minimum S (test s 1) C)
    (hu : Isolated i u S C) (hv : Isolated j v S C) (hne' : u ≠ v) :
    firstBranch u C ≠ firstBranch v C := by
  induction C generalizing S u v with
  | nil => exact hne'
  | cons g C ih =>
    intro he
    by_cases h1 : g.Reads u ∧ Used C u
    · rw [firstBranch,ite_eq_left h1] at he
      exact hne' (branch_old hm hu.mem he.symm).symm
    by_cases h2 : g.Reads v ∧ Used C v
    · have ev : firstBranch v (g::C) = v := by rw [firstBranch,ite_eq_left h2]
      exact hne' (branch_old hm hv.mem (he.trans ev))
    rw [firstBranch,ite_eq_right h1,firstBranch,ite_eq_right h2] at he
    apply ih hm.rest (hu.next hm.legal.1 h1) (hv.next hm.legal.1 h2) _ he
    unfold nextWire
    split <;> split
    · next ru rv =>
        intro _
        apply no_meeting hs hl hi hj hne (Takes.two ru rv hne')
          (hv.blind _ hu.mem ⟨g,by simp,ru⟩ hne')
          (hu.blind _ hv.mem ⟨g,by simp,rv⟩ hne'.symm) _ hm
        rintro w hw ⟨a,ha,hr⟩
        have used : Used (g::C) w := ⟨a,List.mem_cons_of_mem _ ha,hr⟩
        exact ⟨hu.blind w hw used (by rintro rfl; exact h1 ⟨ru,a,ha,hr⟩),
          hv.blind w hw used (by rintro rfl; exact h2 ⟨rv,a,ha,hr⟩)⟩
    · exact fun e => hm.fresh (Free.of_mem (e.symm ▸ hv.mem))
    · exact fun e => hm.fresh (Free.of_mem (e ▸ hu.mem))
    · exact hne'

theorem private_path (hs : s.Nodup) (hl : 3 ≤ s.length)
    (h : Minimum (inputs s) (test s 1) C) (hn : C.length + 2 ≤ 2*s.length) :
    ∃ i ∈ s, Private (bit i) C := by
  apply Classical.byContradiction
  intro no
  let L := s.map (fun i => firstBranch (bit i) C)
  have unique : L.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hi hj ne =>
      different_branches hs hl hi hj ne h (.start hi) (.start hj) (fun e => ne (bit_inj e))) hs
  have rep : ∀ w ∈ L, Repeated C w := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact branch_repeated (fun hp => no ⟨i,hi,hp⟩)
  cases C with
  | nil => exact (test_vital hs (by omega)).not_free hs (by omega) (by simpa using h.result)
  | cons g C =>
    have := h.extra_reads hs (by simp) (fun _ hi => (test_vital hs (by omega)).used h hi)
      unique rep
    simp only [L,List.length_map] at this
    omega

end Mod4B2
