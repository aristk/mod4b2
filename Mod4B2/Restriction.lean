import Mod4B2.Circuits

set_option autoImplicit false

namespace Mod4B2

/-!
# Restricting and recompiling a circuit

A simulation supplies each old wire after an input substitution as a
unary function of one new wire. Unary functions cost nothing at a gate
because they can be absorbed into its truth table. Each erased gate
below is charged just once, even when both its inputs become constant.
-/

open Classical

theorem op_congr (p : Op) {a b c d : Bool} (ha : a = b) (hb : c = d) : p a c = p b d := by
  rw [ha,hb]

def Fixed (f : Signal) : Prop := ∃ b, ∀ x, f x = b

def Erased (ρ : Input → Input) (g : Gate) : Prop :=
  Fixed (g.left ∘ ρ) ∨ Fixed (g.right ∘ ρ) ∨ Fixed (g.out ∘ ρ)

noncomputable def deleted (ρ : Input → Input) (C : Program) : Program :=
  C.filter (fun g => decide (Erased ρ g))

def Sim (ρ : Input → Input) (S T : Pool) : Prop :=
  ∀ w, S w → Free T (w ∘ ρ)

variable {S T U : Pool} {u w f : Signal} {C D : Program} {g : Gate}
variable {ρ : Input → Input} {s : List Nat} {k : Nat}

theorem Fixed.free (h : Fixed f) (hu : S u) : Free S f := by
  obtain ⟨b,hb⟩ := h
  exact ⟨u,hu,fun _ => b,hb⟩

theorem Fixed.unary (h : Fixed u) (p : Bool → Bool) (hp : ∀ x, f x = p (u x)) :
    Fixed f := by
  obtain ⟨b,hb⟩ := h
  exact ⟨p b,fun x => (hp x).trans (congrArg p (hb x))⟩

theorem Fixed.reader (h : Fixed (u ∘ ρ)) (hr : g.Reads u) : Erased ρ g := by
  rcases hr with rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)

theorem Fixed.both (hl : Fixed (g.left ∘ ρ)) (hr : Fixed (g.right ∘ ρ)) :
    Fixed (g.out ∘ ρ) := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  exact ⟨g.op a b,fun x => op_congr g.op (ha x) (hb x)⟩

@[simp] theorem mem_deleted : g ∈ deleted ρ C ↔ g ∈ C ∧ Erased ρ g := by
  simp [deleted]

@[simp] theorem deleted_append (ρ : Input → Input) (C D : Program) :
    deleted ρ (C ++ D) = deleted ρ C ++ deleted ρ D := by
  simp [deleted]

theorem deleted_cons_yes (h : Erased ρ g) (C : Program) :
    deleted ρ (g::C) = g::deleted ρ C := by
  simp [deleted,h]

theorem deleted_cons_no (h : ¬ Erased ρ g) (C : Program) :
    deleted ρ (g::C) = deleted ρ C := by
  simp [deleted,h]

theorem Sim.free (h : Sim ρ S T) (hf : Free S f) : Free T (f ∘ ρ) := by
  obtain ⟨v,hv,p,hp⟩ := hf
  exact (h v hv).unary p (fun x => hp (ρ x))

theorem Sim.mono (h : Sim ρ S T) (ht : ∀ v, T v → U v) : Sim ρ S U :=
  fun _ hw => (h _ hw).mono ht

theorem Sim.put (h : Sim ρ S T) (hw : Free T (w ∘ ρ)) :
    Sim ρ (put S w) T := by
  rintro v (hv | rfl)
  · exact h _ hv
  · exact hw

theorem Sim.refl (S : Pool) : Sim id S S := fun _ h => Free.of_mem h

theorem Sim.gate (h : Sim ρ S T) (hg : g.Ready S) :
    ∃ a : Gate, a.Ready T ∧ a.out = g.out ∘ ρ := by
  obtain ⟨u,hu,p,hp⟩ := h _ hg.1
  obtain ⟨v,hv,q,hq⟩ := h _ hg.2
  exact ⟨⟨u,v,fun x y => g.op (p x) (q y)⟩,⟨hu,hv⟩,
    funext fun x => (op_congr g.op (hp x) (hq x)).symm⟩

theorem Sim.erase (h : Sim ρ S T) (hg : g.Ready S) (he : Erased ρ g) :
    Free T (g.out ∘ ρ) := by
  rcases he with ⟨b,hb⟩ | ⟨b,hb⟩ | hf
  · exact (h _ hg.2).unary (g.op b) (fun x => congrArg (fun z => g.op z (g.right (ρ x))) (hb x))
  · exact (h _ hg.1).unary (fun z => g.op z b) (fun x => congrArg (g.op (g.left (ρ x))) (hb x))
  obtain ⟨v,hv,_⟩ := h _ hg.1
  exact hf.free hv

/-- Recompile all gates and count the ones that can be bypassed. -/
theorem Legal.compile (hc : Legal S C) (h : Sim ρ S T) :
    ∃ D, Legal T D ∧ D.length + (deleted ρ C).length ≤ C.length ∧
      Sim ρ (reach S C) (reach T D) := by
  induction C generalizing S T with
  | nil => exact ⟨[],trivial,by simp [deleted],by simpa using h⟩
  | cons g C ih =>
    rw [reach_cons]
    by_cases he : Erased ρ g
    · obtain ⟨D,hD,hl,hr⟩ := ih hc.2 (h.put (h.erase hc.1 he))
      refine ⟨D,hD,?_,hr⟩
      rw [deleted_cons_yes he]
      simp only [List.length_cons]
      omega
    obtain ⟨a,ha,ea⟩ := h.gate hc.1
    have hs : Sim ρ (put S g.out) (put T a.out) := by
      apply (h.mono (U := put T a.out) (fun _ hw => .inl hw)).put
      exact Free.of_mem (.inr ea.symm)
    obtain ⟨D,hD,hl,hr⟩ := ih hc.2 hs
    refine ⟨a::D,⟨ha,hD⟩,?_,by rw [reach_cons]; exact hr⟩
    rw [deleted_cons_no he]
    simp only [List.length_cons]
    omega

theorem Computes.restrict (hc : Computes S C f) (h : Sim ρ S T) :
    ∃ D, Computes T D (f ∘ ρ) ∧ D.length + (deleted ρ C).length ≤ C.length := by
  obtain ⟨D,hD,hl,hr⟩ := hc.legal.compile h
  exact ⟨D,⟨hD,hr.free hc.result⟩,hl⟩

theorem Computes.change (hc : Computes S C f) (h : Sim id S T) :
    Cost T f C.length := by
  obtain ⟨D,hD,hl⟩ := hc.restrict h
  exact ⟨D,hD,by omega⟩

theorem Computes.prepend (hc : Legal S C) (hd : Computes (reach S C) D f) :
    Computes S (C ++ D) f :=
  ⟨legal_append.mpr ⟨hc,hd.legal⟩,by rw [reach_append]; exact hd.result⟩

theorem computes_append :
    Computes S (C ++ D) f ↔ Legal S C ∧ Computes (reach S C) D f := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := legal_append.mp h.legal
    exact ⟨hl,hr,by rw [← reach_append]; exact h.result⟩
  · rintro ⟨hc,hd⟩
    exact hd.prepend hc

theorem computes_cons :
    Computes S (g::C) f ↔ g.Ready S ∧ Computes (put S g.out) C f := by
  constructor
  · intro h
    exact ⟨h.legal.1,h.legal.2,by rw [← reach_cons]; exact h.result⟩
  · rintro ⟨hg,hc⟩
    exact ⟨⟨hg,hc.legal⟩,by rw [reach_cons]; exact hc.result⟩

theorem Minimum.tail (h : Minimum S f (C ++ D)) : Minimum (reach S C) f D := by
  obtain ⟨hc,hd⟩ := computes_append.mp h.toComputes
  refine ⟨hd,fun E he => ?_⟩
  have := h.optimal _ (he.prepend hc)
  simpa using this

theorem Minimum.rest (h : Minimum S f (g::C)) : Minimum (put S g.out) f C := by
  obtain ⟨hg,hc⟩ := computes_cons.mp h.toComputes
  refine ⟨hc,fun D hd => ?_⟩
  exact Nat.le_of_succ_le_succ (h.optimal (g::D) (computes_cons.mpr ⟨hg,hd⟩))

theorem Minimum.fresh (h : Minimum S f (g::C)) : ¬ Free S g.out := by
  intro hg
  have hs : Sim id (put S g.out) S := (Sim.refl S).put hg
  have := h.le (h.rest.toComputes.change hs)
  simp at this
  omega

end Mod4B2
