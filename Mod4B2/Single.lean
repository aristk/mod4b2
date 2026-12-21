import Mod4B2.Information

set_option autoImplicit false

namespace Mod4B2

/-!
# One-input restrictions

Unless a restriction already costs three gates, an input read by two
different gates is read exclusively by XORs and has no third reader.
-/

theorem length_subset {α : Type} {L R : List α} (hu : L.Nodup)
    (hs : ∀ a ∈ L, a ∈ R) : L.length ≤ R.length := by
  classical
  induction L generalizing R with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp hu
    have hm := hs a List.mem_cons_self
    have hpos : 0 < R.length := List.length_pos_of_mem hm
    have hl := ih (R := R.erase a) hu (by
      intro b hb
      rw [List.mem_erase_of_ne (show b ≠ a from fun e => ha (e ▸ hb))]
      exact hs _ (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem hm] at hl
    simp only [List.length_cons]
    omega

variable {S : Pool} {f u v : Signal} {C D : Program} {a b c g : Gate}
variable {s : List Nat} {i j : Nat} {ρ : Input → Input}

theorem length_two (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b) : 2 ≤ C.length := by
  apply length_subset (L := [a,b])
  · simp [hn]
  · simpa using And.intro ha hb

theorem at_most_two (hl : C.length ≤ 2) (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b)
    (hc : c ∈ C) : c = a ∨ c = b := by
  apply Classical.byContradiction
  intro h
  have hn1 : c ≠ a := fun e => h (.inl e)
  have hn2 : c ≠ b := fun e => h (.inr e)
  have h3 : 3 ≤ C.length := by
    apply length_subset (L := [c,a,b])
    · simp [hn1,hn2,hn]
    · simpa using And.intro hc (And.intro ha hb)
  omega

theorem Fixed.through (hu : Fixed (u ∘ ρ)) (hv : Fixed (v ∘ ρ)) (hne : u ≠ v)
    (ha : g.Reads u) (hb : g.Reads v) : Fixed (g.out ∘ ρ) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · contradiction
  · exact Fixed.both hu hv
  · exact Fixed.both hv hu
  · contradiction

theorem Minimum.fixed_reader (h : Minimum S f C) (hg : g ∈ C)
    (hx : Fixed (g.out ∘ ρ)) (hf : ¬ Fixed (f ∘ ρ)) :
    ∃ a ∈ C, a.Reads g.out ∧ a ∈ deleted ρ C := by
  obtain ⟨a,ha,hr⟩ := h.reader hg (not_unary_of_fixed hx hf)
  exact ⟨a,ha,hr,mem_deleted.mpr ⟨ha,hx.reader hr⟩⟩

theorem Minimum.three (h : Minimum S f C) (hu : S u)
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (h1 : a.Reads u) (h2 : b.Reads u)
    (hx : Fixed (u ∘ ρ)) (hy : Fixed (a.out ∘ ρ)) (hf : ¬ Fixed (f ∘ ρ)) :
    3 ≤ (deleted ρ C).length := by
  by_cases h0 : (deleted ρ C).length ≤ 2
  · have hd : ∀ {w}, w ∈ deleted ρ C → w = a ∨ w = b := fun {_} => at_most_two h0 (mem_deleted.mpr ⟨ha,hx.reader h1⟩)
      (mem_deleted.mpr ⟨hb,hx.reader h2⟩) hne
    obtain ⟨c,_,hr,hc⟩ := h.fixed_reader ha hy hf
    rcases hd hc with hc' | hc' <;> subst c
    · exact False.elim (h.no_loop ha hr)
    have hneq : u ≠ a.out := fun e => h.new_output ha (Free.of_mem (e ▸ hu))
    have hz := hx.through hy hneq h2 hr
    obtain ⟨d,_,ht,hd'⟩ := h.fixed_reader hb hz hf
    rcases hd hd' with he | he <;> subst d
    · exact False.elim (h.no_cycle hb ha hr ht)
    · exact False.elim (h.no_loop hb ht)
  omega

def Quiet (s : List Nat) (C : Program) : Prop :=
  ∀ i ∈ s, ∀ b, (deleted (setBit i b) C).length ≤ 2

theorem fixed_input (i : Nat) (b : Bool) : Fixed (bit i ∘ setBit i b) :=
  ⟨b,fun _ => setBit_eq _ _ _⟩

theorem Quiet.two (h : Quiet s C) (hi : i ∈ s)
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (h1 : a.Reads (bit i)) (h2 : b.Reads (bit i))
    (hc : c ∈ C) (h3 : c.Reads (bit i)) : c = a ∨ c = b := by
  have hx := fixed_input i false
  exact at_most_two (h i hi false) (mem_deleted.mpr ⟨ha,hx.reader h1⟩)
    (mem_deleted.mpr ⟨hb,hx.reader h2⟩) hne (mem_deleted.mpr ⟨hc,hx.reader h3⟩)

theorem Quiet.parity {r : Nat} (h : Quiet s C) (hc : Minimum (inputs s) (test s r) C)
    (hs : s.Nodup) (hl : 4 ≤ s.length) (hi : i ∈ s)
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (h1 : a.Reads (bit i)) (h2 : b.Reads (bit i)) :
    a.Parity := by
  rcases hc.kind ha h1 with hp | ⟨z,e,hz⟩
  · exact hp
  have hp := List.perm_cons_erase hi
  have ht := (List.nodup_cons.mp (hp.nodup_iff.mp hs)).2
  have hlen : 3 ≤ (s.erase i).length := by
    rw [List.length_erase_of_mem hi]
    omega
  have hf : ¬ Fixed (test s r ∘ setBit i z) := by
    rw [single_restriction hs hp]
    exact test_nonconstant ht hlen _
  have hx : Fixed (a.out ∘ setBit i z) :=
    ⟨e,fun x => hz _ (setBit_eq _ _ x)⟩
  have := hc.three (bit_mem hi) ha hb hne h1 h2 (fixed_input _ _) hx hf
  have := h i hi z
  omega

/-- Only the input list changes. The remaining gates are recompiled. -/
theorem fix_input {r : Nat} (h : Computes (inputs s) C (test s r)) (hs : s.Nodup)
    (hi : i ∈ s) (b : Bool) :
    ∃ D, Computes (inputs (s.erase i)) D (test (s.erase i) (lowerResidue r b)) ∧
        D.length + (deleted (setBit i b) C).length ≤ C.length := by
  have hp := List.perm_cons_erase hi
  have hh := h.restrict (sim_single hp b)
  rwa [single_restriction hs hp] at hh

end Mod4B2
