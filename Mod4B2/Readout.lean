import Mod4B2.Counter
import Mod4B2.Residues
import Mod4B2.Formula

set_option autoImplicit false

namespace Mod4B2

/-!
# Testing a prescribed residue with one input left

If the encoding agrees with the desired parity, the readout uses two
gates. Otherwise we first change the encoding with one extra XOR.
-/

namespace Encoding

def choose (m r : Nat) : Bool := if m%2 = 0 then !parity r else high m

def matchLow (r : Nat) (p z : Bool) : Bool := decide ((p ^^ z) = parity r)

def matchHigh (r : Nat) (ok l : Bool) : Bool := ok && decide (l = high r)

def readout (i r : Nat) (e : Bool) (C : Net) : Net :=
  let D := (⟨.prev 1,.input i,matchLow r⟩ : Instruction) :: C
  if e = !parity r then
    ⟨.prev 0,.prev 1,matchHigh r⟩ :: D
  else
    ⟨.prev 1,.prev 0,matchHigh r⟩ :: ⟨.prev 1,.prev 2,Bool.xor⟩ :: D

def assemble (i : Nat) (s : List Nat) (r : Nat) : Circuit :=
  let e := choose s.length r
  ⟨readout i r e (block s e),.prev 0,id⟩

theorem choose_ok (m r : Nat) : Allowed m (choose m r) := by
  unfold Allowed choose
  split <;> simp_all

theorem gates_needed {m : Nat} (hl : 2 ≤ m) (r : Nat) :
    5*m/2-3 + 2 + (if choose m r = !parity r then 0 else 1) = formula (m+1) r := by
  unfold formula choose
  by_cases hm : m%2 = 0
  · have hn : (m+1)%4 ≠ 2*r%4 := by omega
    rw [ite_eq_left hm,ite_eq_left rfl,ite_eq_right hn]
    omega
  rw [ite_eq_right hm]
  have he : high m = !parity r ↔ (m+1)%4 = 2*r%4 := by
    apply Iff.intro
    · intro h
      by_cases hr : r%2 = 1 <;> simp [parity,high,hr] at h <;> omega
    · intro h
      by_cases hr : r%2 = 1 <;> simp [parity,high,hr] <;> omega
  simp only [he]
  split <;> omega

variable {i r : Nat} {s : List Nat} {e : Bool} {C : Net}

theorem Counter.readout_valid (h : Counter s e C) (hl : 2 ≤ s.length) (i r : Nat) :
    validNet (i::s) (readout i r e C) := by
  have hc : validNet (i::s) C := h.valid.mono (by intro a ha; simp [ha])
  have hn := h.len
  unfold readout
  dsimp only
  split <;> simp [validNet,Wire.valid,hc] <;> omega

theorem Counter.readout_value (h : Counter s e C) (i r : Nat) :
    value (readout i r e C) (.prev 0) = test (i::s) r := by
  funext x
  by_cases he : e = !parity r
  · simp only [readout,↓reduceIte,value_top,value_earlier,value_input,bit,h.low,h.top,
      test,count_cons,finish,matchLow,matchHigh,he]
  have hn : (!e) = !parity r := by rw [Bool.not_eq_not.mp he]
  simp only [readout,ite_eq_right he,value_top,value_earlier,value_input,bit,h.low,h.top,
    test,count_cons,finish,matchLow,matchHigh,convert,hn]

theorem assemble_correct (i : Nat) (s : List Nat) (r : Nat) (hl : 2 ≤ s.length) :
    (assemble i s r).valid (i::s) ∧ (assemble i s r).eval = test (i::s) r ∧
      (assemble i s r).size = formula (i::s).length r := by
  let e := choose s.length r
  have h := block_correct s e hl (choose_ok _ _)
  have hn : (assemble i s r).size = formula (i::s).length r := by
    rw [List.length_cons,← gates_needed hl]
    change (readout i r e (block s e)).length = _ + 2 + (if e = !parity r then 0 else 1)
    unfold readout
    dsimp only
    split <;> simp only [List.length_cons,h.len] <;> omega
  refine ⟨⟨h.readout_valid hl i r,?_⟩,h.readout_value i r,hn⟩
  change 0 < (assemble i s r).size
  rw [hn,List.length_cons,← gates_needed hl]
  omega

end Encoding
end Mod4B2
