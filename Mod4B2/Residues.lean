import Mod4B2.Restriction

set_option autoImplicit false

namespace Mod4B2

/-!
# Residues on finite lists of distinct input names
-/

/-- The count of ones on the named inputs, reduced modulo four. -/
def test (s : List Nat) (r : Nat) : Signal :=
  fun x => decide (s.countP x % 4 = r % 4)

def setBit (i : Nat) (b : Bool) (x : Input) : Input :=
  fun k => if k = i then b else x k

def pair (i j : Nat) (u v : Signal) (x : Input) : Input :=
  setBit i (u x) (setBit j (v x) x)

def lowerResidue (r : Nat) (b : Bool) : Nat := if b then r+3 else r

variable {s t : List Nat} {i j r k : Nat} {b : Bool}

theorem inputs_perm (h : s.Perm t) : inputs s = inputs t := by
  funext w
  simp only [inputs,h.mem_iff]

theorem test_perm (h : s.Perm t) (r : Nat) : test s r = test t r := by
  funext x
  simp only [test,h.countP_eq]

theorem test_mod (s : List Nat) (r : Nat) : test s (r % 4) = test s r := by
  funext x
  simp [test]

theorem split_pair (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∃ t, s.Perm (i::j::t) := by
  have hm := (List.mem_erase_of_ne hne.symm).mpr hj
  exact ⟨_,(List.perm_cons_erase hi).trans ((List.perm_cons_erase hm).cons i)⟩

@[simp] theorem setBit_eq (i : Nat) (b : Bool) (x : Input) : setBit i b x i = b := by
  simp [setBit]

theorem setBit_ne (h : k ≠ i) (b : Bool) (x : Input) : setBit i b x k = x k := by
  simp [setBit,h]

theorem setBit_count (hi : i ∉ s) (x : Input) (b : Bool) :
    s.countP (setBit i b x) = s.countP x := by
  exact List.countP_congr fun k hk => by rw [setBit_ne (i := i) (k := k) (fun e => hi (e ▸ hk))]

theorem realize_count (hs : s.Nodup) (hk : k ≤ s.length) :
    ∃ x : Input, s.countP x = k := by
  induction s generalizing k with
  | nil => exact ⟨fun _ => false,by simp at hk; simp [hk]⟩
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    cases k with
    | zero => exact ⟨fun _ => false, List.countP_eq_zero.mpr fun _ _ => by simp⟩
    | succ k =>
      obtain ⟨x,hx⟩ := ih hs (Nat.le_of_succ_le_succ hk)
      exact ⟨setBit i true x,by rw [List.countP_cons_of_pos (setBit_eq _ _ _),setBit_count hi,hx]⟩

theorem test_nonconstant (hs : s.Nodup) (hl : 3 ≤ s.length) (r : Nat) :
    ¬ Fixed (test s r) := by
  obtain ⟨x,hx⟩ := realize_count hs (k := r%4) (by omega)
  obtain ⟨y,hy⟩ := realize_count hs (k := (r+1)%4) (by omega)
  rintro ⟨b,hb⟩
  have he := (hb x).trans (hb y).symm
  have hne : (r+1)%4 ≠ r%4 := by omega
  simp [test,hx,hy,hne] at he

theorem single_restriction (hs : s.Nodup) (hp : s.Perm (i::t)) (r : Nat) (b : Bool) :
    test s r ∘ setBit i b = test t (lowerResidue r b) := by
  have hi := (List.nodup_cons.mp (hp.nodup_iff.mp hs)).1
  funext x
  rw [test_perm hp]
  apply Bool.eq_iff_iff.mpr
  simp only [test,Function.comp_apply,List.countP_cons,setBit_count hi,setBit_eq,decide_eq_true_eq]
  cases b <;> simp [lowerResidue] <;> omega

theorem sim_single (hp : s.Perm (i::t)) (b : Bool) :
    Sim (setBit i b) (inputs s) (inputs t) := by
  rw [inputs_perm hp]
  rintro w (rfl | ⟨k,hk,rfl⟩)
  · exact Free.of_mem (u := zero) (.inl rfl)
  by_cases e : k = i
  · subst k
    exact ⟨zero,.inl rfl,fun _ => b,fun x => setBit_eq _ _ _⟩
  · exact ⟨bit k,bit_mem ((List.mem_cons.mp hk).resolve_left e),id,fun x => setBit_ne e _ x⟩

@[simp] theorem pair_left (i j : Nat) (u v : Signal) (x : Input) :
    pair i j u v x i = u x := setBit_eq _ _ _

theorem pair_right (hne : i ≠ j) (u v : Signal) (x : Input) :
    pair i j u v x j = v x := by
  rw [pair,setBit_ne hne.symm,setBit_eq]

theorem pair_ne (hi : k ≠ i) (hj : k ≠ j) (u v : Signal) (x : Input) :
    pair i j u v x k = x k := by
  rw [pair,setBit_ne hi,setBit_ne hj]

theorem pair_count (hs : s.Nodup) (hp : s.Perm (i::j::t)) (u v : Signal) (x : Input) :
    s.countP (pair i j u v x) = t.countP x + (v x).toNat + (u x).toNat := by
  have hn := hp.nodup_iff.mp hs
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have hcount : t.countP (pair i j u v x) = t.countP x :=
    (setBit_count hn.1.2 _ _).trans (setBit_count hn.2.1 _ _)
  rw [hp.countP_eq,count_cons,count_cons,pair_left,pair_right hn.1.1,hcount]

theorem opposite (hs : s.Nodup) (hp : s.Perm (i::j::t)) (r : Nat) (u : Signal) :
    test s r ∘ pair i j u (fun x => !(u x)) = test t (r+3) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [test,Function.comp_apply,pair_count hs hp,decide_eq_true_eq]
  cases u x <;> simp <;> omega

theorem pair_test (hs : s.Nodup) (hp : s.Perm (i::j::t)) (r : Nat)
    (x : Input) (a b : Bool) :
    test s r (pair i j (fun _ => a) (fun _ => b) x) =
    decide ((t.countP x + b.toNat + a.toNat) % 4 = r % 4) := by
  simp only [test,pair_count hs hp]

/-- Weight zero modulo four on four bits means all adjacent bits agree. -/
theorem equal_four (i j k l : Nat) (x : Input) :
    test [i,j,k,l] 0 x = decide (x i = x j ∧ x j = x k ∧ x k = x l) := by
  have hn : [i,j,k,l].countP x ≤ 4 := List.countP_le_length
  have hp : [i,j,k,l].countP x %4 = 0%4 ↔
      [i,j,k,l].countP x = 0 ∨ [i,j,k,l].countP x = 4 := by omega
  have he : [i,j,k,l].countP x = 4 ↔
      x i = true ∧ x j = true ∧ x k = true ∧ x l = true := by
    simpa using List.countP_eq_length (l := [i,j,k,l]) (p := x)
  apply Bool.eq_iff_iff.mpr
  simp only [test,decide_eq_true_eq,hp,he]
  simp [List.countP_eq_zero]
  symm
  constructor
  · rintro ⟨hij,hjk,hkl⟩
    rw [hij,hjk,hkl]
    cases x l <;> simp
  · rintro (⟨hi,hj,hk,hl⟩|⟨hi,hj,hk,hl⟩) <;> simp [hi,hj,hk,hl]

end Mod4B2
