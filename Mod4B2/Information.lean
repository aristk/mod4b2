import Mod4B2.Minimal
import Mod4B2.Residues

set_option autoImplicit false

namespace Mod4B2

/-!
# How many primary input wires must be read twice?

A single gate cannot be the only reader of both inputs if their three
weights induce three different functions of the remaining inputs.
-/

variable {S : Pool} {f u : Signal} {C : Program} {g : Gate}
variable {s t : List Nat} {i j r : Nat}

theorem Minimum.not_free (h : Minimum S f (g::C)) : ¬ Free S f := by
  intro hf
  have := h.le hf.cost
  simp at this

theorem Minimum.not_unary (h : Minimum S f (g::C)) (hu : S u) : ¬ Unary u f :=
  fun hp => h.not_free ⟨_,hu,hp⟩

/-- An invariant on signals can be checked one gate at a time. -/
theorem Legal.propagate (h : Legal S C) (P : Signal → Prop) (hs : ∀ w, S w → P w)
    (step : ∀ a ∈ C, P a.left → P a.right → P a.out) :
    ∀ w, reach S C w → P w := by
  induction C generalizing S with
  | nil => simpa using hs
  | cons g C ih =>
    rw [reach_cons]
    refine ih h.2 ?_ (fun a ha => step a (List.mem_cons_of_mem _ ha))
    rintro w (hw|rfl)
    · exact hs _ hw
    · exact step g List.mem_cons_self (hs _ h.1.1) (hs _ h.1.2)

/-- A cut can ignore signals that cannot be the output. -/
theorem Computes.agree (h : Computes S C f) (P : Signal → Prop) {x y : Input}
    (hs : ∀ w, S w → ¬ P w → w x = w y)
    (step : ∀ g ∈ C, (¬ P g.left → g.left x = g.left y) →
      (¬ P g.right → g.right x = g.right y) → ¬ P g.out → g.out x = g.out y)
    (ho : ∀ w, P w → ¬ Unary w f) : f x = f y := by
  obtain ⟨w,hw,q,hq⟩ := h.result
  have he := h.legal.propagate (fun v => ¬ P v → v x = v y) hs step w hw
  exact (hq x).trans ((congrArg q (he (fun hp => ho w hp ⟨q,hq⟩))).trans (hq y).symm)

theorem agree_pair_inputs {a b c d : Signal} {x : Input}
    (w : Signal) (hw : inputs s w) (hn : ¬ (w = bit i ∨ w = bit j)) :
    w (pair i j a b x) = w (pair i j c d x) := by
  rcases hw with rfl | ⟨k,_,rfl⟩
  · rfl
  have hi : k ≠ i := fun e => hn (.inl (congrArg bit e))
  have hj : k ≠ j := fun e => hn (.inr (congrArg bit e))
  simp only [bit,pair_ne hi hj]

theorem Minimum.only_pair (h : Minimum S f (g::C)) {u v : Signal}
    (hu : S u) (hv : S v) (ha : Avoids C u) (hb : Avoids C v) {x y : Input}
    (hs : ∀ w, S w → ¬ (w = u ∨ w = v) → w x = w y)
    (he : g.out x = g.out y) : f x = f y := by
  apply h.rest.toComputes.agree (fun w => w = u ∨ w = v)
  · rintro w (hw | rfl) hn
    · exact hs w hw hn
    · exact he
  · intro a hm hl hr _
    exact op_congr a.op
      (hl (by rintro (e|e); exact ha a hm (.inl e); exact hb a hm (.inl e)))
      (hr (by rintro (e|e); exact ha a hm (.inr e); exact hb a hm (.inr e)))
  · rintro w (rfl | rfl)
    · exact h.not_unary hu
    · exact h.not_unary hv

theorem distinguish (hs : t.Nodup) (hl : 2 ≤ t.length) (r : Nat) {a b : Nat}
    (hab : a < b) (hb : b ≤ 2) :
    ∃ x : Input, decide ((t.countP x+a)%4 = r%4) ≠ decide ((t.countP x+b)%4 = r%4) := by
  have hr : r%4 < 4 := Nat.mod_lt _ (by decide)
  by_cases ha : (r%4+4-a)%4 ≤ 2
  · obtain ⟨x,hx⟩ := realize_count hs (Nat.le_trans ha hl)
    refine ⟨x,?_⟩
    rw [hx]
    simp
    omega
  · have hc : (r%4+4-b)%4 ≤ 2 := by omega
    obtain ⟨x,hx⟩ := realize_count hs (Nat.le_trans hc hl)
    refine ⟨x,?_⟩
    rw [hx]
    simp
    omega

theorem Gate.pigeonhole (g : Gate) :
    ∃ a b c d : Bool, b.toNat + a.toNat < d.toNat + c.toNat ∧ g.op a b = g.op c d := by
  by_cases h : g.op false false = g.op true false
  · exact ⟨false,false,true,false,by decide,h⟩
  by_cases k : g.op true false = g.op true true
  · exact ⟨true,false,true,true,by decide,k⟩
  refine ⟨false,false,true,true,by decide,?_⟩
  revert h k
  cases g.op false false <;> cases g.op true false <;> cases g.op true true <;> decide

theorem Minimum.repeated (h : Minimum (inputs s) (test s r) (g::C))
    (hs : s.Nodup) (hl : 4 ≤ s.length) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hx : g.left = bit i) (hy : g.right = bit j) :
    ∃ a ∈ C, a.Reads (bit i) ∨ a.Reads (bit j) := by
  obtain ⟨t,hp⟩ := split_pair hi hj hne
  have ht := (List.nodup_cons.mp (List.nodup_cons.mp (hp.nodup_iff.mp hs)).2).2
  have hlen : 2 ≤ t.length := by
    have := hp.length_eq
    simp only [List.length_cons] at this
    omega
  obtain ⟨a,b,c,d,hab,he⟩ := g.pigeonhole
  obtain ⟨x,hx'⟩ := distinguish ht hlen r hab (by cases d <;> cases c <;> decide)
  apply Classical.byContradiction
  intro hn
  have h1 : Avoids C (bit i) := fun u hu hr => hn ⟨u,hu,.inl hr⟩
  have h2 : Avoids C (bit j) := fun u hu hr => hn ⟨u,hu,.inr hr⟩
  apply hx'
  rw [← Nat.add_assoc,← Nat.add_assoc,← pair_test hs hp r x a b, ← pair_test hs hp r x c d]
  apply h.only_pair (bit_mem hi) (bit_mem hj) h1 h2 agree_pair_inputs
  simpa only [Gate.out,hx,hy,bit,pair_left,pair_right hne] using he

end Mod4B2
