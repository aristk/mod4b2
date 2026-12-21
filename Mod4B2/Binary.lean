import Mod4B2.Frontier

set_option autoImplicit false

namespace Mod4B2

/-!
# One- and two-gate decompositions

When two consecutive gates share both pieces of information, a single
binary truth table replaces them. This elementary compression also
applies if one of the pieces is available only up to a change of phase.
-/

def Binary (x y f : Signal) : Prop := ∃ o : Op, ∀ z, f z = o (x z) (y z)

def Split (x y w f : Signal) : Prop :=
  ∃ p o : Op, ∀ z, f z = o (p (x z) (y z)) (w z)

variable {S : Pool} {x y w u f : Signal} {g a b : Gate} {C : Program}

theorem Binary.swap (h : Binary x y f) : Binary y x f := by
  obtain ⟨o,he⟩ := h
  exact ⟨fun p q => o q p,he⟩

theorem Split.swap (h : Split x y w f) : Split y x w f := by
  obtain ⟨p,o,he⟩ := h
  exact ⟨fun a b => p b a,o,he⟩

theorem Binary.unary (h : Binary x y u) (hu : Unary u f) : Binary x y f := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨p,hp⟩ := hu
  exact ⟨fun a b => p (o a b),fun z => by rw [hp,ho]⟩

theorem Binary.cost (h : Binary x y f) (hx : S x) (hy : S y) : Cost S f 1 := by
  obtain ⟨o,ho⟩ := h
  exact Cost.step (g := ⟨x,y,o⟩) ⟨hx,hy⟩
    (Free.cost ⟨_,.inr rfl,id,ho⟩)

theorem Binary.split (h : Binary x y f) (w : Signal) : Split x y w f := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o,fun a _ => a,ho⟩

theorem Takes.binary (h : Takes g x y) : Binary x y g.out := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g.op,fun _ => rfl⟩
  · exact ⟨fun a b => g.op b a,fun _ => rfl⟩

theorem Gate.Reads.other_input (hr : g.Reads x) :
    ∃ y, g.Reads y ∧ Binary x y g.out ∧ ∀ v, g.Reads v → v = x ∨ v = y := by
  rcases hr with rfl|rfl
  · exact ⟨g.right,.inr rfl,⟨g.op,fun _ => rfl⟩,
      fun _ h => h.imp Eq.symm Eq.symm⟩
  · exact ⟨g.left,.inl rfl,⟨fun a b => g.op b a,fun _ => rfl⟩,
      fun _ h => h.symm.imp Eq.symm Eq.symm⟩

theorem Minimum.final (h : Minimum S f [g]) : Unary g.out f := by
  obtain ⟨w,hw,hq⟩ := h.result
  rcases hw with hw|⟨a,ha,e⟩
  · exact False.elim (h.not_unary hw hq)
  rw [List.mem_singleton.mp ha] at e
  exact e ▸ hq

theorem Minimum.last_reads (h : Minimum S f [a,b]) : b.Reads a.out := by
  obtain ⟨g,hg,hr⟩ := h.active (h.rest.not_unary (.inr rfl))
  exact List.mem_singleton.mp hg ▸ hr

theorem Minimum.last_side (h : Minimum S f [a,b]) :
    ∃ v, S v ∧ b.Reads v ∧ Binary a.out v f := by
  obtain ⟨v,hv,he,_⟩ := h.last_reads.other_input
  have hm := h.rest.legal.1.mem hv
  rcases hm with hm|rfl
  · exact ⟨v,hm,hv,he.unary h.rest.final⟩
  obtain ⟨o,ho⟩ := he
  exact False.elim (h.rest.fresh ⟨a.out,.inr rfl,fun x => o x x,ho⟩)

theorem Minimum.no_compress (h : Minimum S f [a,b]) (hx : S x) (hy : S y) :
    ¬ Binary x y f := by
  intro he
  have := h.le (he.cost hx hy)
  contradiction

theorem Minimum.unshared (h : Minimum S f [a,b]) (ht : Takes a x y)
    (hf : Binary a.out w f) : w ≠ x ∧ w ≠ y := by
  have hx : S x ∧ S y := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.legal.1
    · exact h.legal.1.symm
  obtain ⟨p,hp⟩ := ht.binary
  obtain ⟨o,ho⟩ := hf
  constructor
  · rintro rfl
    exact h.no_compress hx.1 hx.2 ⟨fun r s => o (p r s) r,fun z => by rw [ho,hp]⟩
  · rintro rfl
    exact h.no_compress hx.1 hx.2 ⟨fun r s => o (p r s) s,fun z => by rw [ho,hp]⟩

theorem Gate.Ready.binary (hg : g.Ready (scope [x,y])) : Binary x y g.out := by
  have hw : ∀ v, scope [x,y] v → Binary x y v := by
    intro v hv
    simp only [scope,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨fun _ _ => false,fun _ => rfl⟩
    · exact ⟨fun a _ => a,fun _ => rfl⟩
    · exact ⟨fun _ b => b,fun _ => rfl⟩
  obtain ⟨p,hp⟩ := hw _ hg.1
  obtain ⟨o,ho⟩ := hw _ hg.2
  exact ⟨fun a b => g.op (p a b) (o a b),fun z => by rw [Gate.out,hp,ho]⟩

theorem Binary.compose (hp : Binary x y u) (ho : Binary u w f) : Split x y w f := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨o,ho⟩ := ho
  exact ⟨p,o,fun z => by rw [ho,hp]⟩

theorem Minimum.split_last (h : Minimum (scope [x,y,w]) f [a,b])
    (hf : Binary a.out w f) : Split x y w f := by
  obtain ⟨h1,h2⟩ := h.unshared (.inl ⟨rfl,rfl⟩) hf
  have aux : ∀ u, scope [x,y,w] u → w ≠ u → scope [x,y] u :=
    fun u hu hn => by simpa [scope,Ne.symm hn] using hu
  have ha : a.Ready (scope [x,y]) := ⟨aux _ h.legal.1.1 h1,aux _ h.legal.1.2 h2⟩
  exact ha.binary.compose hf

theorem Minimum.rescope {L R : List Signal} (h : Minimum (scope L) f C)
    (hp : L.Perm R) : Minimum (scope R) f C := by
  have he : scope L = scope R := by funext u; simp only [scope,hp.mem_iff]
  exact he ▸ h

theorem scope_three {v : Signal} (hv : scope [x,y,w] v) :
    v = zero ∨ v = x ∨ v = y ∨ v = w := by simpa [scope] using hv

theorem two_gate_split (h : Cost (scope [x,y,w]) f 2) :
    Split x y w f ∨ Split x w y f ∨ Split y w x f := by
  have hx : ∀ {g : Gate}, scope [x,y,w] (g.left) → scope [x,y,w] (g.right) →
      Binary g.left g.right f →
      Split x y w f ∨ Split x w y f ∨ Split y w x f := by
    intro g hl hr hf
    obtain ⟨o,ho⟩ := hf
    let a : Gate := ⟨g.left,g.right,o⟩
    have hh : Unary a.out f := ⟨id,ho⟩
    by_cases hw : a.Reads w
    · by_cases hy : a.Reads y
      · by_cases hn : w = y
        · subst w
          have hg : a.Ready (scope [x,y]) := ⟨by simpa [scope,a] using hl,by simpa [scope,a] using hr⟩
          exact .inl ((hg.binary.unary hh).split _)
        have hg : a.Ready (scope [y,w]) := by
          rcases hw with e|e <;> rcases hy with e'|e'
          · exact False.elim (hn (e.symm.trans e'))
          · simp [Gate.Ready,scope,e,e']
          · simp [Gate.Ready,scope,e,e']
          · exact False.elim (hn (e.symm.trans e'))
        exact .inr (.inr ((hg.binary.unary hh).split _))
      have hg : a.Ready (scope [x,w]) := by
        have h1 : g.left ≠ y := fun e => hy (.inl e)
        have h2 : g.right ≠ y := fun e => hy (.inr e)
        exact ⟨by simpa [scope,a,h1] using hl,by simpa [scope,a,h2] using hr⟩
      exact .inr (.inl ((hg.binary.unary hh).split _))
    have hg : a.Ready (scope [x,y]) := by
      have h1 : g.left ≠ w := fun e => hw (.inl e)
      have h2 : g.right ≠ w := fun e => hw (.inr e)
      exact ⟨by simpa [scope,a,h1] using hl,by simpa [scope,a,h2] using hr⟩
    exact .inl ((hg.binary.unary hh).split _)
  obtain ⟨D,hD,hn⟩ := h.minimum
  match D with
  | [] =>
    obtain ⟨v,hv,p,hp⟩ := hD.result
    rw [reach_nil] at hv
    rcases scope_three hv with rfl|rfl|rfl|rfl
    · exact .inl ⟨fun _ _ => false,fun _ _ => p false,hp⟩
    · exact .inl ⟨fun a _ => a,fun a _ => p a,hp⟩
    · exact .inl ⟨fun _ b => b,fun a _ => p a,hp⟩
    · exact .inl ⟨fun _ _ => false,fun _ b => p b,hp⟩
  | [a] =>
    exact hx (g := a) hD.legal.1.1 hD.legal.1.2
      ((Takes.binary (g := a) (.inl ⟨rfl,rfl⟩)).unary hD.final)
  | [a,b] =>
    obtain ⟨v,hv,hb,he⟩ := hD.last_side
    rcases scope_three hv with rfl|rfl|rfl|rfl
    · exact False.elim (hD.rest.not_fixed_arg hb ⟨false,fun _ => rfl⟩)
    · exact .inr (.inr ((hD.rescope (List.Perm.swap _ _ _ |>.trans
        ((List.Perm.swap _ _ _).cons _))).split_last he))
    · exact .inr (.inl ((hD.rescope ((List.Perm.swap _ _ _).cons _)).split_last he))
    · exact .inl (hD.split_last he)
  | _::_::_::_ => simp at hn

end Mod4B2
