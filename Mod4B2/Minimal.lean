import Mod4B2.Restriction

set_option autoImplicit false

namespace Mod4B2

/-!
# Minimal programs, live signals and gate types
-/

def Avoids (C : Program) (u : Signal) : Prop := ∀ g ∈ C, ¬ g.Reads u

def Unary (u f : Signal) : Prop := ∃ q : Bool → Bool, ∀ x, f x = q (u x)

def Gate.Parity (g : Gate) : Prop :=
  ∃ p, ∀ a b, g.op a b = ((a ^^ b) ^^ p)

def Blocks (g : Gate) (u : Signal) : Prop :=
  ∃ b c, ∀ x, u x = b → g.out x = c

variable {S T : Pool} {u w f : Signal} {A B C D : Program} {g a b : Gate}
variable {ρ : Input → Input} {s : List Nat}

theorem Legal.replace (h : Legal S C)
    (ht : ∀ a ∈ C, ∀ v, a.Reads v → S v → T v) : Legal T C := by
  induction C generalizing S T with
  | nil => trivial
  | cons g C ih =>
    have hg := ht g List.mem_cons_self
    refine ⟨⟨hg _ (.inl rfl) h.1.1,hg _ (.inr rfl) h.1.2⟩,ih h.2 ?_⟩
    intro a ha v hr
    exact Or.imp (ht a (List.mem_cons_of_mem _ ha) v hr) id

theorem Legal.drop (h : Legal (put S u) C) (hno : Avoids C u) : Legal S C := by
  apply h.replace
  rintro a ha v hr (hv|rfl)
  · exact hv
  · exact False.elim (hno a ha hr)

theorem Computes.drop (h : Computes (put S u) C f) (hno : Avoids C u)
    (hout : ¬ Unary u f) : Computes S C f := by
  refine ⟨h.legal.drop hno,?_⟩
  obtain ⟨v,(hv | e) | hg,hq⟩ := h.result
  · exact ⟨v,.inl hv,hq⟩
  · exact False.elim (hout (e ▸ hq))
  · exact ⟨v,.inr hg,hq⟩

theorem Minimum.active (h : Minimum S f (g::C)) (hout : ¬ Unary g.out f) :
    ∃ a ∈ C, a.Reads g.out := by
  apply Classical.byContradiction
  intro hn
  have ha : Avoids C g.out := fun a ha hr => hn ⟨a,ha,hr⟩
  have := h.optimal C (h.rest.toComputes.drop ha hout)
  simp only [List.length_cons] at this
  omega

theorem Minimum.reader (h : Minimum S f C) (hg : g ∈ C)
    (hout : ¬ Unary g.out f) : ∃ a ∈ C, a.Reads g.out := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
  obtain ⟨a,ha,hr⟩ := h.tail.active hout
  exact ⟨a,List.mem_append_right _ (List.mem_cons_of_mem _ ha),hr⟩

theorem not_unary_of_fixed (hv : Fixed (u ∘ ρ)) (hf : ¬ Fixed (f ∘ ρ)) :
    ¬ Unary u f := by
  rintro ⟨p,hp⟩
  exact hf (hv.unary p fun x => hp (ρ x))

theorem Minimum.new_output (h : Minimum S f C) (hg : g ∈ C) : ¬ Free S g.out := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
  exact fun hp => h.tail.fresh (hp.mono fun _ hv => .inl hv)

theorem Minimum.no_old_reader (h : Minimum S f (A ++ g::B)) : Avoids A g.out := by
  intro a ha hr
  have hl := (legal_append.mp h.legal).1
  exact h.tail.fresh (Free.of_mem ((hl.ready ha).mem hr))

theorem Minimum.nodup (h : Minimum S f C) : C.Nodup := by
  induction C generalizing S with
  | nil => simp
  | cons g C ih =>
    exact List.nodup_cons.mpr ⟨fun hg => h.rest.new_output hg (Free.of_mem (.inr rfl)),ih h.rest⟩

theorem Minimum.no_loop (h : Minimum S f C) (hg : g ∈ C) : ¬ g.Reads g.out := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
  exact fun hr => h.tail.fresh (Free.of_mem (h.tail.legal.1.mem hr))

theorem Minimum.no_cycle (h : Minimum S f C) (ha : a ∈ C) (hb : b ∈ C)
    (hr : a.Reads b.out) : ¬ b.Reads a.out := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ha
  intro hs
  rcases List.mem_append.mp hb with h' | h'
  · exact h.no_old_reader b h' hs
  rcases List.mem_cons.mp h' with rfl | h'
  · exact h.no_loop (List.mem_append_right _ List.mem_cons_self) hr
  have hx := h.tail.legal.1.mem hr
  exact h.tail.rest.new_output h' (Free.of_mem (.inl hx))

theorem Minimum.distinct (h : Minimum S f (g::C)) : g.left ≠ g.right := by
  intro e
  apply h.fresh
  exact ⟨g.left,h.legal.1.1,fun v => g.op v v,fun x => by simp [Gate.out,e]⟩

theorem Minimum.not_fixed_arg (h : Minimum S f (g::C)) (hr : g.Reads u) : ¬ Fixed u := by
  intro hf
  exact h.fresh ((Sim.refl S).erase h.legal.1 (Fixed.reader (ρ := id) hf hr))

theorem Minimum.head_bits (h : Minimum (inputs s) f (g::C)) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ g.left = bit i ∧ g.right = bit j := by
  have hz : Fixed zero := ⟨false,fun _ => rfl⟩
  rcases h.legal.1.1 with h0 | ⟨i,hi,hl⟩
  · exact False.elim (h.not_fixed_arg (.inl h0) hz)
  rcases h.legal.1.2 with h0 | ⟨j,hj,hr⟩
  · exact False.elim (h.not_fixed_arg (.inr h0) hz)
  exact ⟨i,hi,j,hj,fun e => h.distinct (hl.trans ((congrArg bit e).trans hr.symm)),hl,hr⟩

theorem Gate.Parity.eval (h : g.Parity) (hl : g.left = u) (hr : g.right = w) :
    ∃ p, ∀ x, g.out x = ((u x ^^ w x) ^^ p) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => by simp only [Gate.out,hp,hl,hr]⟩

theorem Gate.Reads.split (hr : g.Reads u) :
    ∃ v, (g.left = u ∧ g.right = v) ∨ (g.left = v ∧ g.right = u) := by
  rcases hr with h | h
  · exact ⟨g.right,.inl ⟨h,rfl⟩⟩
  · exact ⟨g.left,.inr ⟨rfl,h⟩⟩

theorem Gate.Parity.other (h : g.Parity) (hr : g.Reads u) :
    ∃ v p, g.Reads v ∧ (g.left = u ∧ g.right = v ∨ g.left = v ∧ g.right = u) ∧
        ∀ x, g.out x = ((u x ^^ v x) ^^ p) := by
  obtain ⟨v,⟨hl,ht⟩ | ⟨hl,ht⟩⟩ := hr.split
  · obtain ⟨p,hp⟩ := h.eval hl ht
    exact ⟨v,p,.inr ht,.inl ⟨hl,ht⟩,hp⟩
  · obtain ⟨p,hp⟩ := h.eval hl ht
    exact ⟨v,p,.inl hl,.inr ⟨hl,ht⟩,fun x => (hp x).trans (by rw [Bool.xor_comm (v x)])⟩

private theorem rows (o : Op) (h : ∀ a, o a false ≠ o a true) (a b : Bool) :
    o a b = (o a false ^^ b) := by
  cases b
  · simp
  have ht := h a
  revert ht
  cases o a false <;> cases o a true <;> decide

private theorem analyze (o : Op) :
    (∃ p, ∀ a b, o a b = ((a ^^ b) ^^ p)) ∨
    (∃ c, ∀ b, o c b = o c false) ∨ (∀ a b, o a b = o false b) := by
  by_cases h : ∀ a, o a false ≠ o a true
  · by_cases he : o false false = o true false
    · right; right
      intro a b
      cases a <;> simp only [rows o h _ b,he]
    · left
      refine ⟨o false false,fun a b => ?_⟩
      rw [rows o h]
      cases a <;> cases b <;> revert he <;>
        cases o false false <;> cases o true false <;> decide
  · right; left
    apply Classical.byContradiction
    intro hn
    exact h fun a he => hn ⟨a,fun b => by cases b <;> simp [he]⟩

theorem Minimum.kind (h : Minimum S f C) (hg : g ∈ C) (hr : g.Reads u) :
    g.Parity ∨ Blocks g u := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
  rcases hr with rfl | rfl
  · rcases analyze g.op with hp | ⟨c,hc⟩ | hu
    · exact .inl hp
    · exact .inr ⟨c,g.op c false,fun x hx => by simp only [Gate.out,hx,hc]⟩
    · exact False.elim (h.tail.fresh ⟨_,h.tail.legal.1.2,g.op false,fun _ => hu _ _⟩)
  · rcases analyze (fun x y => g.op y x) with ⟨p,hp⟩ | ⟨c,hc⟩ | hu
    · exact .inl ⟨p,fun a b => (hp b a).trans (by rw [Bool.xor_comm b])⟩
    · exact .inr ⟨c,g.op false c,fun x hx => by simp only [Gate.out,hx,hc]⟩
    · exact False.elim (h.tail.fresh ⟨_,h.tail.legal.1.1,fun z => g.op z false,fun _ => hu _ _⟩)

end Mod4B2
