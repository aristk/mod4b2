set_option autoImplicit false

namespace Mod4B2

/-!
# Elementary Boolean identities

A nonconstant unary map is a change of phase. The Boolean derivative
of any unary map scales its argument's derivative by a constant.
-/

theorem bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b :=
  (Bool.eq_not_of_ne ha).trans (Bool.eq_not_of_ne hb).symm

theorem two_values (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  by_cases ha : a = c
  · exact .inr (.inl ha)
  by_cases hb : b = c
  · exact .inr (.inr hb)
  exact .inl (bool_eq_of_ne ha hb)

theorem bool_both {p : Bool → Prop} {a b : Bool} (hn : a ≠ b) (ha : p a) (hb : p b) :
    ∀ c, p c := by
  intro c
  rcases two_values c a b with h|h|h
  · exact h ▸ ha
  · exact h ▸ hb
  · contradiction

theorem xor_cancel (u v : Bool) : ((u ^^ v) ^^ v) = u := by
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem xor_cancel_left (u v : Bool) : (u ^^ (u ^^ v)) = v := by
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem unary_phase {p : Bool → Bool} (h : p false ≠ p true) (b : Bool) :
    p b = (p false ^^ b) := by
  cases b
  · exact (Bool.xor_false _).symm
  · rw [Bool.xor_true]
    exact Bool.eq_not_of_ne (Ne.symm h)

theorem unary_difference (p : Bool → Bool) (x y : Bool) :
    (p x ^^ p y) = ((x ^^ y) && (p false ^^ p true)) := by
  by_cases h : p false = p true
  · have hc (b : Bool) : p b = p true := by cases b <;> simp [h]
    simp only [hc,Bool.xor_self,Bool.and_false]
  · have he : (p false ^^ p true) = true := by rw [Bool.eq_not_of_ne h,Bool.not_xor_self]
    rw [he,Bool.and_true,unary_phase h x,unary_phase h y,Bool.xor_comm (p false) x,
      Bool.xor_assoc,xor_cancel_left]

theorem bit_complement_sum (x : Bool) : x.toNat + (!x).toNat = 1 := by
  cases x <;> rfl

theorem bit_sum_one (x y : Bool) : x.toNat + y.toNat = 1 ↔ (x ^^ y) = true := by
  by_cases h : x = y
  · rw [h,Bool.xor_self]
    simp
    omega
  · rw [Bool.eq_not_of_ne (Ne.symm h),bit_complement_sum,Bool.xor_not_self]
    simp

end Mod4B2
