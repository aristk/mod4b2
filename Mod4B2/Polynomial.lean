import Mod4B2.Circuits

set_option autoImplicit false

namespace Mod4B2

/-!
# Algebraic normal form of one instruction

The circuit printer displays each gate as a polynomial over the
two-element field. Its coefficients are finite differences at zero.
-/

/-- Constant, linear and quadratic coefficients in that order. -/
structure Polynomial where
  constant : Bool
  left : Bool
  right : Bool
  product : Bool

namespace Polynomial

def eval (p : Polynomial) (x y : Bool) : Bool :=
  p.constant ^^ (p.left && x) ^^ (p.right && y) ^^ (p.product && x && y)

def ofOp (o : Op) : Polynomial :=
  let dx := fun b => o false b ^^ o true b
  ⟨o false false, dx false, o false false ^^ o false true, dx false ^^ dx true⟩

theorem affine (f : Bool → Bool) (x : Bool) :
    f x = (f false ^^ ((f false ^^ f true) && x)) := by
  rw [Bool.and_comm,← Bool.false_xor x,← unary_difference f,xor_cancel_left,Bool.false_xor]

theorem eval_ofOp (o : Op) (x y : Bool) : (ofOp o).eval x y = o x y := by
  let dx := fun b => o false b ^^ o true b
  have hx : o x y = (o false y ^^ (dx y && x)) := affine (fun a => o a y) x
  rw [hx,affine (o false) y,affine dx y,Bool.and_xor_distrib_right (dx false) _ x]
  simp only [ofOp,eval,dx,Bool.and_comm,Bool.and_left_comm,
    Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

end Polynomial
end Mod4B2
