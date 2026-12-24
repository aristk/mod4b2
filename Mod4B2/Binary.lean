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

variable {S : Pool} {x y w u v f : Signal} {g a b : Gate}

theorem Binary.swap (h : Binary x y f) : Binary y x f := by
  obtain ⟨o,he⟩ := h
  exact ⟨fun p q => o q p,he⟩

theorem Binary.agree (h : Binary u v w) {x y : Input}
    (hu : u x = u y) (hv : v x = v y) : w x = w y := by
  obtain ⟨o,ho⟩ := h
  exact (ho x).trans ((op_congr o hu hv).trans (ho y).symm)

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

theorem Binary.unary (h : Binary x y u) (hu : Unary u f) : Binary x y f := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨p,hp⟩ := hu
  exact ⟨fun a b => p (o a b),fun z => by rw [hp,ho]⟩

theorem Binary.cost (h : Binary x y f) (hx : S x) (hy : S y) : Cost S f 1 := by
  obtain ⟨o,ho⟩ := h
  exact Cost.step (g := ⟨x,y,o⟩) ⟨hx,hy⟩
    (Free.cost ⟨_,.inr rfl,id,ho⟩)

theorem Takes.binary (h : Takes g x y) : Binary x y g.out := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g.op,fun _ => rfl⟩
  · exact ⟨fun a b => g.op b a,fun _ => rfl⟩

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
    ∃ v, S v ∧ Takes b a.out v ∧ Binary a.out v f := by
  obtain ⟨v,hv,ht,hn⟩ := h.rest.other_side h.last_reads
  exact ⟨v,hv.resolve_right hn,ht,ht.binary.unary h.rest.final⟩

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

theorem Minimum.independent (h : Minimum S f [a,b]) (hv : Binary a.out v f) :
    ¬ a.Reads v := by
  obtain ⟨h1,h2⟩ := h.unshared (.inl ⟨rfl,rfl⟩) hv
  exact fun hr => hr.elim (Ne.symm h1) (Ne.symm h2)

end Mod4B2
