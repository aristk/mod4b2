import Mod4B2.Frontier

set_option autoImplicit false

namespace Mod4B2

/-!
# Essential primary inputs

If the target weight is attained and there are at least two inputs,
each input is essential and no one wire suffices.
-/

variable {s : List Nat} {i j r : Nat} {C : Program} {g : Gate}

theorem sensitive (hs : s.Nodup) (hi : i ∈ s) (hr : r%4 ≤ s.length) :
    ∃ x, test s r (setBit i false x) ≠ test s r (setBit i true x) := by
  have he := List.perm_cons_erase hi
  have hs' := he.nodup_iff.mp hs
  have hl := he.length_eq
  simp only [List.length_cons] at hl
  obtain ⟨x,hx⟩ := realize_count hs'.tail (k := r%4 - 1) (by simp only [List.tail_cons]; omega)
  refine ⟨x,?_⟩
  have hn := (List.nodup_cons.mp hs').1
  rw [test_perm he]
  simp only [test,List.countP_cons,setBit_count hn,setBit_eq,
    Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  change (s.erase i).countP x = r%4-1 at hx
  rw [hx]
  by_cases h0 : r%4 = 0
  · simp [h0]
  have h1 : (r%4-1)%4 ≠ r%4 := by omega
  have h2 : (r%4-1+1)%4 = r%4 := by omega
  simp [h1,h2]

def Except (i : Nat) (x y : Input) := ∀ j, j ≠ i → x j = y j

def Vital (s : List Nat) (f : Signal) :=
  ∀ i ∈ s, ∃ x y, Except i x y ∧ f x ≠ f y

variable {f : Signal}

theorem Vital.used (h : Vital s f) (hm : Minimum (inputs s) f (g::C)) (hi : i ∈ s) :
    Used (g::C) (bit i) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,y,hxy,hne⟩ := h i hi
  apply hne
  apply hm.toComputes.agree (fun w => w = bit i)
  · rintro w (rfl|⟨a,_,rfl⟩) he
    · rfl
    · exact hxy a (fun e => he (congrArg bit e))
  · intro a ha hl hr _
    exact op_congr a.op (hl fun e => hn ⟨a,ha,.inl e⟩) (hr fun e => hn ⟨a,ha,.inr e⟩)
  · rintro _ rfl
    exact hm.not_unary (bit_mem hi)

theorem Vital.not_free (h : Vital s f) (hs : s.Nodup) (hl : 2 ≤ s.length) :
    ¬ Free (inputs s) f := by
  intro hf
  obtain ⟨w,hw,q,hq⟩ := hf
  rcases hw with rfl|⟨j,hj,rfl⟩
  · cases s with
    | nil => simp at hl
    | cons i s =>
      obtain ⟨x,y,_,hne⟩ := h i List.mem_cons_self
      exact hne ((hq x).trans (hq y).symm)
  have hp := List.perm_cons_erase hj
  have hn := (List.nodup_cons.mp (hp.nodup_iff.mp hs)).1
  have hlen := hp.length_eq
  have he : s.erase j ≠ [] := by intro e; simp [e] at hlen; omega
  have hi := List.getLast_mem he
  obtain ⟨x,y,hxy,hne⟩ := h _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hi))
  exact hne ((hq x).trans ((congrArg q (hxy j (fun e => hn (Eq.mp (congrArg (fun a => a ∈ s.erase j) e.symm) hi)))).trans (hq y).symm))

theorem test_vital (hs : s.Nodup) (hr : r%4 ≤ s.length) : Vital s (test s r) := by
  intro i hi
  obtain ⟨x,hx⟩ := sensitive hs hi hr
  exact ⟨_,_,fun j hj => by simp only [setBit_ne hj],hx⟩

theorem test_live (h : Minimum (inputs s) (test s r) (g::C)) (hs : s.Nodup)
    (hr : r%4 ≤ s.length) : Live (test s r) (g::C) (s.map bit) :=
  live_bits h hs fun _ hi => (test_vital hs hr).used h hi

theorem needs_inputs (h : Minimum (inputs s) (test s r) C) (hs : s.Nodup)
    (hl : 2 ≤ s.length) (hr : r%4 ≤ s.length) : s.length ≤ C.length + 1 := by
  cases C with
  | nil => exact False.elim ((test_vital hs hr).not_free hs hl (by simpa using h.result))
  | cons g C => simpa using (test_live h hs hr).width

end Mod4B2
