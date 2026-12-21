import Mod4B2.Circuits

set_option autoImplicit false

namespace Mod4B2

/-!
# Arithmetic for the two-bit encoding

For a count m the two stored bits are its parity p and
L = h XOR (e AND p), where h is the next bit. The encoding flag
e is a design choice and flips on each two-input extension.
-/

namespace Encoding

def parity (m : Nat) := decide (m%2 = 1)
def high (m : Nat) := parity (m/2)
def upper (m : Nat) (e : Bool) := high m ^^ (e && parity m)

def seed (e : Bool) : Op := if e then Bool.or else Bool.and

/-- The gate after the two local parities a and u have been formed. -/
def correction (e : Bool) (a u : Bool) :=
  if e then !a && u else a || u

theorem parity_succ (m : Nat) : parity (m+1) = !(parity m) := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

theorem high_succ (m : Nat) : high (m+1) = (high m ^^ parity m) := by
  by_cases he : m%2 = 1
  · have hm : (m+1)/2 = m/2+1 := by omega
    rw [high,hm,parity_succ]
    simp [high,show parity m = true by simp [parity,he]]
  · have hm : (m+1)/2 = m/2 := by omega
    simp [high,hm,show parity m = false by simp [parity,he]]

theorem parity_bit (m : Nat) (x : Bool) :
    parity (m+x.toNat) = (parity m ^^ x) := by
  cases x <;> simp [parity_succ]

theorem high_bit (m : Nat) (x : Bool) :
    high (m+x.toNat) = (high m ^^ (parity m && x)) := by
  cases x <;> simp [high_succ]

theorem two (m : Nat) (x y : Bool) :
    parity (m+y.toNat+x.toNat) = (parity m ^^ (x ^^ y)) := by
  rw [parity_bit,parity_bit,Bool.xor_assoc,Bool.xor_comm y]

/-- The carry from three bits, written using two parities. -/
theorem carry (p x y : Bool) :
    ((p && y) ^^ ((p ^^ y) && x)) = (x ^^ ((x ^^ y) && (x ^^ p))) := by
  simp only [Bool.and_xor_distrib_left,Bool.and_xor_distrib_right,Bool.and_self]
  rw [← Bool.xor_assoc x,← Bool.xor_assoc x,Bool.xor_self,Bool.false_xor]
  simp only [Bool.and_comm,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem correction_eq (e a u : Bool) :
    correction e a u = ((u ^^ (a && u)) ^^ (!e && a)) := by
  cases a <;> simp [correction]

theorem change_flag (e p a : Bool) :
    (!e && (p ^^ a)) = ((e && p) ^^ (p ^^ (!e && a))) := by
  cases e <;> simp

theorem two_high (m : Nat) (x y : Bool) (e : Bool) :
    upper (m+y.toNat+x.toNat) (!e) =
      (upper m e ^^ correction e (x ^^ y) (x ^^ parity m)) := by
  rw [upper,two,high_bit,high_bit,parity_bit,upper,Bool.xor_assoc (high m),carry,
    change_flag,correction_eq]
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem single (z : Bool) : parity z.toNat = z ∧ high z.toNat = false := by
  cases z <;> exact ⟨rfl,rfl⟩

theorem two_seed (x y e : Bool) :
    parity (y.toNat+x.toNat) = (x ^^ y) ∧ upper (y.toNat+x.toNat) e = seed e x y := by
  have hp := parity_bit y.toNat x
  rw [(single y).1,Bool.xor_comm y] at hp
  refine ⟨hp,?_⟩
  have hor : ((x && y) ^^ (x ^^ y)) = (x || y) := by cases x <;> simp
  rw [upper,hp,high_bit,(single y).1,(single y).2,Bool.and_comm y]
  cases e <;> simp [seed,hor]

theorem three_seed (x y z : Bool) :
    parity (z.toNat+y.toNat+x.toNat) = ((x ^^ y) ^^ z) ∧
      upper (z.toNat+y.toNat+x.toNat) true = ((x ^^ y) || (x ^^ z)) := by
  constructor
  · rw [two,(single z).1,Bool.xor_comm z]
  · have he := two_high z.toNat x y false
    simpa [correction,upper,(single z).1,(single z).2] using he

theorem convert (m : Nat) (e : Bool) : (upper m e ^^ parity m) = upper m (!e) := by
  cases e <;> simp [upper]

theorem bits_determine (n r : Nat) :
    n%4 = r%4 ↔ parity n = parity r ∧ high n = high r := by
  simp only [parity,high,decide_eq_decide]
  omega

theorem finish (m r : Nat) (z : Bool) :
    decide ((m+z.toNat)%4 = r%4) =
      (decide ((parity m ^^ z) = parity r) && decide (upper m (!parity r) = high r)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true_iff,bits_determine,parity_bit,high_bit,upper]
  by_cases he : (parity m ^^ z) = parity r
  · rw [← he]
    cases parity m <;> simp
  simp [he]

end Encoding
end Mod4B2
