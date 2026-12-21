import Mod4B2.Encoding
import Mod4B2.Network

set_option autoImplicit false

namespace Mod4B2

/-!
# A verified counter for the two low bits of the Hamming weight

The most recent gate stores the encoded high bit, the preceding one
stores parity. Each call of extend adds exactly five instructions.
-/

namespace Encoding

def initTwo (i j : Nat) (e : Bool) : Net :=
  [⟨.input i,.input j,seed e⟩,
   ⟨.input i,.input j,Bool.xor⟩]

def initThree (i j k : Nat) : Net :=
  [⟨.prev 2,.prev 1,Bool.or⟩,
   ⟨.prev 1,.input k,Bool.xor⟩,
   ⟨.input i,.input k,Bool.xor⟩,
   ⟨.input i,.input j,Bool.xor⟩]

def extend (i j : Nat) (e : Bool) (C : Net) : Net :=
  ⟨.prev 4,.prev 1,Bool.xor⟩ ::
  ⟨.prev 4,.prev 2,Bool.xor⟩ ::
  ⟨.prev 1,.prev 0,correction e⟩ ::
  ⟨.input i,.prev 2,Bool.xor⟩ ::
  ⟨.input i,.input j,Bool.xor⟩ :: C

def block : List Nat → Bool → Net
  | [i,j], e => initTwo i j e
  | [i,j,k], _ => initThree i j k
  | i::j::k::l::s, e => extend i j (!e) (block (k::l::s) (!e))
  | _, _ => []

def Allowed (n : Nat) (e : Bool) : Prop := n%2 = 0 ∨ e = high n

structure Counter (s : List Nat) (e : Bool) (C : Net) : Prop where
  valid : validNet s C
  len : C.length = 5*s.length/2-3
  low : ∀ x, value C (.prev 1) x = parity (s.countP x)
  top : ∀ x, value C (.prev 0) x = upper (s.countP x) e

variable {i j k l : Nat} {s : List Nat} {e : Bool} {C : Net}

theorem count_cons (i : Nat) (s : List Nat) (x : Input) :
    (i::s).countP x = s.countP x + (x i).toNat := by
  rw [List.countP_cons]
  cases x i <;> rfl

theorem init_two (i j : Nat) (e : Bool) : Counter [i,j] e (initTwo i j e) := by
  refine ⟨by simp [initTwo,validNet,Wire.valid],by simp [initTwo],?_,?_⟩
  · intro x
    simp only [initTwo,value_earlier,value_top,value_input,bit,count_cons,List.countP_nil,Nat.zero_add]
    exact (two_seed (x i) (x j) e).1.symm
  · intro x
    simp only [initTwo,value_top,value_input,bit,count_cons,List.countP_nil,Nat.zero_add]
    exact (two_seed (x i) (x j) e).2.symm

theorem init_three (i j k : Nat) : Counter [i,j,k] true (initThree i j k) := by
  refine ⟨by simp [initThree,validNet,Wire.valid],by simp [initThree],?_,?_⟩
  · intro x
    simp only [initThree,value_earlier,value_top,value_input,bit,count_cons,List.countP_nil,Nat.zero_add]
    exact (three_seed (x i) (x j) (x k)).1.symm
  · intro x
    simp only [initThree,value_earlier,value_top,value_input,bit,count_cons,List.countP_nil,Nat.zero_add]
    exact (three_seed (x i) (x j) (x k)).2.symm

theorem Counter.extend_pair (h : Counter s e C) (hl : 2 ≤ s.length) (i j : Nat) :
    Counter (i::j::s) (!e) (extend i j e C) := by
  have hn := h.len
  refine ⟨?_,?_,?_,?_⟩
  · have hs : validNet (i::j::s) C := h.valid.mono (by intro a ha; simp [ha])
    simp [extend,validNet,Wire.valid,hs]
    omega
  · simp only [extend,List.length_cons]
    omega
  · intro x
    simp only [extend,value_earlier,value_top,value_input,bit,h.low,count_cons,two]
  · intro x
    simp only [extend,value_earlier,value_top,value_input,bit,h.low,h.top,count_cons,two_high]

theorem Allowed.prev (h : Allowed (k+2) e) : Allowed k (!e) := by
  rcases h with hn|rfl
  · exact .inl (by omega)
  · right
    rw [high,show (k+2)/2 = k/2+1 by omega,parity_succ,Bool.not_not]
    rfl

theorem block_correct (s : List Nat) (e : Bool) (hl : 2 ≤ s.length) (he : Allowed s.length e) :
    Counter s e (block s e) := by
  match s with
  | [] | [_] => simp at hl
  | [i,j] => exact init_two _ _ _
  | [i,j,k] =>
    have he' : e = true := by simpa [Allowed,high,parity] using he
    subst e
    exact init_three _ _ _
  | i::j::k::l::s =>
    have h := (block_correct (k::l::s) (!e) (by simp) he.prev).extend_pair (by simp) i j
    rw [Bool.not_not] at h
    exact h

end Encoding
end Mod4B2
