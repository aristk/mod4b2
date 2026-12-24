import Mod4B2.Majority
import Mod4B2.Counter

set_option autoImplicit false

namespace Mod4B2

/-!
# Sharpness of the three-input lemmas

The complement of majority costs four gates by itself. Requiring a
wire sensitive to all three inputs at zero raises the minimum to five.
The five-gate witness uses the same counter as the optimal circuit
for exactly one of four inputs and supplies parity as the extra wire.
-/

open Encoding

def minorityThree (i j k : Nat) : Circuit :=
  ⟨[⟨.input i,.prev 0,Bool.xor⟩,
    ⟨.prev 1,.prev 0,Bool.and⟩,
    ⟨.input i,.input k,Bool.xor⟩,
    ⟨.input i,.input j,Bool.xor⟩],.prev 0,Bool.not⟩

def minorityWithParity (i j k : Nat) : Circuit :=
  ⟨⟨.prev 0,.prev 1,Bool.xor⟩ :: initThree i j k,.prev 0,Bool.not⟩

variable {s : List Nat} {n : Nat}

theorem minority_high (hl : s.length = 3) (x : Input) :
    atMostOne s x = !high (s.countP x) := by
  have hn : s.countP x ≤ s.length := List.countP_le_length
  apply Bool.eq_iff_iff.mpr
  rw [atMostOne_iff]
  simp [high,parity]
  omega

theorem minority_three_correct (i j k : Nat) :
    (minorityThree i j k).eval = atMostOne [i,j,k] := by
  funext x
  rw [minority_high rfl]
  simp only [minorityThree,Circuit.eval,value_top,value_earlier,value_input,bit,
    count_cons,List.countP_nil,Nat.zero_add,pair_high,(single (x k)).1,
    (single (x k)).2,Bool.false_xor]
  cases x i ^^ x j <;> simp

theorem minority_size (hs : s.Nodup) (hl : s.length = 3) :
    Cost (inputs s) (atMostOne s) n ↔ 4 ≤ n := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact Nat.le_trans (four_gates (h := true) hs hl hC) h
  · intro hn
    obtain ⟨i,j,k,rfl⟩ := list_three hl
    exact cost_iff_circuit.mpr ⟨minorityThree i j k,
      by simp [minorityThree,Circuit.valid,validNet,Wire.valid,Circuit.size],
      hn,minority_three_correct i j k⟩

theorem joint_witness (i j k : Nat) :
    (minorityWithParity i j k).eval = atMostOne [i,j,k] ∧
    FullChange [i,j,k] (value (minorityWithParity i j k).gates (.prev 2)) := by
  have hw := init_three i j k
  constructor
  · funext x
    rw [minority_high rfl]
    simp only [minorityWithParity,Circuit.eval,value_top,hw.top,hw.low,convert]
    simp [upper]
  · intro x hx
    simp only [minorityWithParity,value_earlier,hw.low,hx,blank_count]
    exact Bool.noConfusion

/-- Exact cost of the derivative with the extra sensitive wire. -/
theorem joint_size (hs : s.Nodup) (hl : s.length = 3) :
    (∃ C u, Computes (inputs s) C (atMostOne s) ∧ Free (reach (inputs s) C) u ∧
      FullChange s u ∧ C.length ≤ n) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨C,u,hC,hu,hf,h⟩
    exact Nat.le_trans (joint_lower hs hl hC hu hf) h
  · intro hn
    obtain ⟨i,j,k,rfl⟩ := list_three hl
    let B := minorityWithParity i j k
    have hv : B.valid [i,j,k] := by
      simp [B,minorityWithParity,Circuit.valid,validNet,Wire.valid,Circuit.size,initThree]
    obtain ⟨he,hf⟩ := joint_witness i j k
    refine ⟨expand B.gates,value B.gates (.prev 2),?_,?_,hf,?_⟩
    · rw [← he]
      exact B.computes hv
    · exact Free.of_mem (wire_available (by simp [B,minorityWithParity,Wire.valid,initThree]))
    · rw [expand_length]
      exact hn

end Mod4B2
