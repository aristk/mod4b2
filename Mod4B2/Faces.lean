import Mod4B2.Majority
import Mod4B2.Common

set_option autoImplicit false

namespace Mod4B2

/-!
# Two private input paths cannot meet

With the other inputs set to zero the two-bit face is XOR. With one
other input set to one it is NOR. In both faces the two private input
signals are nonconstant unary maps. The XOR face forces equality of
the two entries on each diagonal of their common gate. The NOR face
distinguishes a pair on a diagonal.
-/

def Blind (i : Nat) (w : Signal) := ∀ x y, Except i x y → w x = w y

variable {i j : Nat} {u v w : Signal} {s d : List Nat} {S : Pool}
variable {g : Gate} {C : Program}

theorem point_change_left (i j : Nat) (z : Input) (a b c : Bool) :
    Except i (point i j z a c) (point i j z b c) := by
  intro k hk
  simp only [point,pair,setBit_ne hk]

theorem point_change_right (i j : Nat) (z : Input) (a b c : Bool) :
    Except j (point i j z c a) (point i j z c b) := by
  intro k hk
  by_cases he : k = i
  · simp [he,point]
  simp only [point,pair,setBit_ne he,setBit_ne hk]

theorem Blind.head (h : Blind i w) (j : Nat) (z : Input) (a b c : Bool) :
    w (point i j z a c) = w (point i j z b c) := h _ _ (point_change_left _ _ _ _ _ _)

theorem Blind.tail (h : Blind j w) (i : Nat) (z : Input) (a b c : Bool) :
    w (point i j z c a) = w (point i j z c b) := h _ _ (point_change_right _ _ _ _ _ _)

theorem Blind.binary (h1 : Blind i u) (h2 : Blind i v) (hb : Binary u v w) : Blind i w :=
  fun x y he => hb.agree (h1 x y he) (h2 x y he)

/-- A face can distinguish inputs only through the intervening gate. -/
def Factors (o F : Op) : Prop :=
  ∃ p q : Bool → Bool, ∀ a b c d,
    o (p a) (q b) = o (p c) (q d) → F a b = F c d

theorem bool_onto {p : Bool → Bool} (h : p false ≠ p true) (b : Bool) :
    ∃ a, p a = b := bool_both (p := fun c => ∃ a, p a = c) h ⟨false,rfl⟩ ⟨true,rfl⟩ b

theorem diagonal {o : Op} (h : Factors o (fun a b => a ^^ b)) (a b : Bool) :
    o a b = o (!a) (!b) := by
  obtain ⟨p,q,hf⟩ := h
  have hp : p false ≠ p true := fun e => Bool.noConfusion (hf false false true false
    (by rw [e]))
  have hq : q false ≠ q true := fun e => Bool.noConfusion (hf false false false true
    (by rw [e]))
  obtain ⟨x,rfl⟩ := bool_onto hp a
  obtain ⟨y,rfl⟩ := bool_onto hq b
  have hpx : p (!x) = !p x := Bool.eq_not_of_ne (by cases x; exact hp.symm; exact hp)
  have hqy : q (!y) = !q y := Bool.eq_not_of_ne (by cases y; exact hq.symm; exact hq)
  rw [← hpx,← hqy]
  apply bool_eq_of_ne (c := o (p (!x)) (q y))
  · intro e
    have := hf _ _ _ _ e
    exact (Bool.eq_not_self _).mp ((Bool.xor_left_inj.mp this))
  · intro e
    have := hf _ _ _ _ e
    exact (Bool.not_eq_self _).mp (Bool.xor_right_inj.mp this)

theorem incompatible {o : Op} (hx : Factors o (fun a b => a ^^ b))
    (hn : Factors o (fun a b => !(a || b))) : False := by
  obtain ⟨p,q,hf⟩ := hn
  have hp : p true ≠ p false := fun e => Bool.noConfusion (hf true false false false
    (by rw [e]))
  have hq : q true ≠ q false := fun e => Bool.noConfusion (hf false true false false
    (by rw [e]))
  apply Bool.noConfusion (hf false false true true ?_)
  rw [Bool.eq_not_of_ne hp,Bool.eq_not_of_ne hq]
  exact diagonal hx _ _

theorem face_factor {f : Signal} {o : Op}
    (ho : ∀ x, g.out x = o (u x) (v x)) (hu : Blind j u) (hv : Blind i v)
    (hk : ∀ a, S a → Used C a → Blind i a ∧ Blind j a) (hc : Minimum S f (g::C))
    (z : Input) (F : Op) (he : ∀ a b, f (point i j z a b) = F a b) : Factors o F := by
  refine ⟨fun a => u (point i j z a false),fun b => v (point i j z false b),?_⟩
  intro a b c d hg
  rw [← he,← he]
  apply hc.rest.toComputes.agree (fun w => S w ∧ ¬ Used C w)
  · rintro w (hw|rfl) hn
    · have h := hk w hw (Classical.byContradiction fun e => hn ⟨hw,e⟩)
      exact (h.1.head _ _ _ _ _).trans (h.2.tail _ _ _ _ _)
    · rw [ho,ho,hu.tail i z b false a,hu.tail i z d false c,
        hv.head j z a false b,hv.head j z c false d]
      exact hg
  · intro t ht h1 h2 _
    exact op_congr t.op (h1 fun h => h.2 ⟨t,ht,.inl rfl⟩) (h2 fun h => h.2 ⟨t,ht,.inr rfl⟩)
  · exact fun _ h => hc.not_unary h.1

theorem no_meeting (hs : s.Nodup) (hl : 3 ≤ s.length) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (ht : Takes g u v) (hu : Blind j u) (hv : Blind i v)
    (hk : ∀ a, S a → Used C a → Blind i a ∧ Blind j a)
    (hc : Minimum S (test s 1) (g::C)) : False := by
  obtain ⟨d,hp⟩ := split_pair hi hj hne
  have hd := (hp.nodup_iff.mp hs).tail.tail
  have he := hp.length_eq
  simp only [List.length_cons] at he
  obtain ⟨x,hx⟩ := realize_count (s := d) hd (k := 0) (by omega)
  obtain ⟨y,hy⟩ := realize_count (s := d) hd (k := 1) (by omega)
  obtain ⟨o,ho⟩ := ht.binary
  apply incompatible (o := o)
  · apply face_factor ho hu hv hk hc x
    intro a b
    rw [point,pair_test hs hp,hx]
    have hl : b.toNat + a.toNat < 4 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add b.toNat_le a.toNat_le) (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Nat.zero_add,Nat.mod_eq_of_lt hl,Bool.xor_comm a]
    exact bit_sum_one _ _
  · apply face_factor ho hu hv hk hc y
    intro a b
    rw [point,pair_test hs hp,hy]
    have hl : 1 + b.toNat + a.toNat < 4 := by
      have := a.toNat_le
      have := b.toNat_le
      omega
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Nat.mod_eq_of_lt hl]
    simp [Nat.add_assoc,and_comm]

end Mod4B2
