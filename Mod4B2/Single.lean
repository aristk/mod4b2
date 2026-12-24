import Mod4B2.Information

set_option autoImplicit false

namespace Mod4B2

/-!
# One-input restrictions

Unless a restriction already costs three gates, an input read by two
different gates is read exclusively by XORs and has no third reader.
-/

theorem length_of_counts {α : Type} [BEq α] [LawfulBEq α] {L R : List α}
    (h : ∀ a, L.count a ≤ R.count a) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons a L ih =>
    have hm : a ∈ R := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by simp) (h a))
    have hl := ih (R := R.erase a) fun b => by
      have hb := h b
      rw [List.count_cons] at hb
      rw [List.count_erase]
      omega
    rw [List.length_erase_of_mem hm] at hl
    have := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

theorem length_subset {α : Type} {L R : List α} (hu : L.Nodup)
    (hs : ∀ a ∈ L, a ∈ R) : L.length ≤ R.length := by
  classical
  apply length_of_counts
  intro a
  by_cases ha : a ∈ L
  · exact Nat.le_trans (List.nodup_iff_count.mp hu a) (List.count_pos_iff.mpr (hs a ha))
  simp [List.count_eq_zero_of_not_mem ha]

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

def Sole (C : Program) (w : Signal) (a : Gate) : Prop :=
  ∀ b ∈ C, b.Reads w → b = a

/-- A marked gate with constant output forces a second mark at its reader.
That second gate cannot read another fixed signal without forcing a third mark. -/
theorem Minimum.unique_when_two {P R : Program} (h : Minimum S f R)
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

theorem Minimum.parity_of_two (hc : Minimum (inputs s) f C) (hi : i ∈ s)
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (h1 : a.Reads (bit i)) (h2 : b.Reads (bit i))
    (hd : ∀ z, (deleted (setBit i z) C).length ≤ 2)
    (hf : ∀ z, ¬ Fixed (f ∘ setBit i z)) : a.Parity := by
  rcases hc.kind ha h1 with hp | ⟨z,e,hz⟩
  · exact hp
  have hx : Fixed (a.out ∘ setBit i z) := ⟨e,fun x => hz _ (setBit_eq _ _ x)⟩
  have hs := hc.unique_when_two (P := []) (hd z) (hf z) ha hx (bit_mem hi) (fixed_input _ _)
  exact False.elim (hne (hs b hb h2).symm)

theorem Quiet.parity {r : Nat} (h : Quiet s C) (hc : Minimum (inputs s) (test s r) C)
    (hs : s.Nodup) (hl : 4 ≤ s.length) (hi : i ∈ s)
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (h1 : a.Reads (bit i)) (h2 : b.Reads (bit i)) :
    a.Parity := by
  apply hc.parity_of_two hi ha hb hne h1 h2 (h i hi)
  intro z
  have hp := List.perm_cons_erase hi
  have ht := (List.nodup_cons.mp (hp.nodup_iff.mp hs)).2
  have hlen : 3 ≤ (s.erase i).length := by
    rw [List.length_erase_of_mem hi]
    omega
  rw [single_restriction hs hp]
  exact test_nonconstant ht hlen _

/-- Only the input list changes. The remaining gates are recompiled. -/
theorem fix_input {r : Nat} (h : Computes (inputs s) C (test s r)) (hs : s.Nodup)
    (hi : i ∈ s) (b : Bool) :
    ∃ D, Computes (inputs (s.erase i)) D (test (s.erase i) (lowerResidue r b)) ∧
        D.length + (deleted (setBit i b) C).length ≤ C.length := by
  have hp := List.perm_cons_erase hi
  have hh := h.restrict (sim_single hp b)
  rwa [single_restriction hs hp] at hh

end Mod4B2
