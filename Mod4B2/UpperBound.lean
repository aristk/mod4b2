import Mod4B2.Readout

set_option autoImplicit false

namespace Mod4B2

/-!
# An executable optimal circuit constructor

The general counter includes the three-input middle residues and all
four-input cases except divisibility by four. The shorter constructions
for the exceptions are given explicitly below.
-/

open Encoding

def constantCircuit (b : Bool) : Circuit := ⟨[],.low,fun _ => b⟩

def smallPair (i j r : Nat) : Circuit :=
  if r%4 = 3 then constantCircuit false else
  ⟨[⟨.input i,.input j,fun a b => decide ((b.toNat+a.toNat)%4 = r%4)⟩],.prev 0,id⟩

def threeEqual (i j k : Nat) (b : Bool) : Circuit :=
  ⟨[⟨.prev 0,.input k,fun p z => p && decide (z = b)⟩,
    ⟨.input i,.input j,fun x y => decide (x = b ∧ y = b)⟩],.prev 0,id⟩

def fourEqual (i j k l : Nat) : Circuit :=
  ⟨[⟨.prev 0,.prev 1,Bool.and⟩,
    ⟨.input k,.input l,fun a b => decide (a = b)⟩,
    ⟨.prev 0,.prev 1,Bool.and⟩,
    ⟨.input j,.input k,fun a b => decide (a = b)⟩,
    ⟨.input i,.input j,fun a b => decide (a = b)⟩],.prev 0,id⟩

/-- Construct the optimal circuit on the specified list of input names. -/
def construct (s : List Nat) (r : Nat) : Circuit :=
  match s with
  | [] => constantCircuit (decide (0 = r%4))
  | [i] => ⟨[],.input i,fun x => decide (x.toNat%4 = r%4)⟩
  | [i,j] => smallPair i j r
  | [i,j,k] =>
    if r%4 = 0 ∨ r%4 = 3 then threeEqual i j k (decide (r%4 = 3))
    else assemble i [j,k] r
  | [i,j,k,l] =>
    if r%4 = 0 then fourEqual i j k l
    else assemble i [j,k,l] r
  | i::s => assemble i s r

def Realizes (s : List Nat) (r : Nat) (B : Circuit) : Prop :=
  B.valid s ∧ B.eval = test s r ∧ B.size = bound s.length r

variable {i j k l r : Nat} {s : List Nat}

theorem smallPair_correct (i j r : Nat) : Realizes [i,j] r (smallPair i j r) := by
  unfold smallPair
  split
  · rename_i h
    refine ⟨⟨trivial,trivial⟩,?_,by simp [constantCircuit,Circuit.size,bound,h]⟩
    funext x
    have hl := List.countP_le_length (l := [i,j]) (p := x)
    simp only [List.length_cons,List.length_nil] at hl
    have hn : [i,j].countP x %4 ≠ r%4 := by omega
    exact (decide_eq_false hn).symm
  · rename_i h
    refine ⟨by simp [Circuit.valid,Circuit.size,validNet,Wire.valid],?_,
      by simp [Circuit.size,bound,h]⟩
    funext x
    simp only [Circuit.eval,id,value_top,value_input,bit,test,count_cons,List.countP_nil,Nat.zero_add]
    rfl

theorem threeEqual_correct (i j k r : Nat) (h : r%4 = 0 ∨ r%4 = 3) :
    Realizes [i,j,k] r (threeEqual i j k (decide (r%4 = 3))) := by
  refine ⟨by simp [threeEqual,Circuit.valid,Circuit.size,validNet,Wire.valid],?_,
    by simp [threeEqual,Circuit.size,bound,h]⟩
  funext x
  have hn : [i,j,k].countP x < 4 :=
    Nat.lt_of_le_of_lt List.countP_le_length (by simp)
  have he : [i,j,k].countP x = 3 ↔ x i = true ∧ x j = true ∧ x k = true := by
    have := List.countP_eq_length (l := [i,j,k]) (p := x)
    simpa using this
  have hz : [i,j,k].countP x = 0 ↔ x i = false ∧ x j = false ∧ x k = false := by
    simp [List.countP_eq_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [threeEqual,Circuit.eval,id,value_top,value_input,bit,test,Nat.mod_eq_of_lt hn,
    Bool.and_eq_true_iff,decide_eq_true_eq]
  rcases h with h|h <;> simp [h,he,hz,and_assoc]

theorem fourEqual_correct (i j k l r : Nat) (h : r%4 = 0) :
    Realizes [i,j,k,l] r (fourEqual i j k l) := by
  refine ⟨by simp [fourEqual,Circuit.valid,Circuit.size,validNet,Wire.valid],?_,
    by simp [fourEqual,Circuit.size,bound,h]⟩
  funext x
  have hn : [i,j,k,l].countP x ≤ 4 := List.countP_le_length
  have hp : [i,j,k,l].countP x %4 = r%4 ↔
      [i,j,k,l].countP x = 0 ∨ [i,j,k,l].countP x = 4 := by omega
  have he : [i,j,k,l].countP x = 4 ↔
      x i = true ∧ x j = true ∧ x k = true ∧ x l = true := by
    simpa using List.countP_eq_length (l := [i,j,k,l]) (p := x)
  apply Bool.eq_iff_iff.mpr
  simp only [fourEqual,Circuit.eval,id,value_top,value_earlier,value_input,bit,test,
    Bool.and_eq_true_iff,decide_eq_true_eq,hp,he]
  simp [List.countP_eq_zero]
  constructor
  · rintro ⟨hkl,hjk,hij⟩
    rw [hij,hjk,hkl]
    cases x l <;> simp
  · rintro (⟨hi,hj,hk,hl⟩|⟨hi,hj,hk,hl⟩) <;> simp [hi,hj,hk,hl]

theorem assemble_realizes (i r : Nat) (hl : 2 ≤ s.length)
    (hb : formula (i::s).length r = bound (i::s).length r) :
    Realizes (i::s) r (assemble i s r) := by
  obtain ⟨hv,he,hn⟩ := assemble_correct i s r hl
  exact ⟨hv,he,hn.trans hb⟩

theorem construct_correct (s : List Nat) (r : Nat) : Realizes s r (construct s r) := by
  match s with
  | [] => exact ⟨⟨trivial,trivial⟩,rfl,rfl⟩
  | [i] =>
    refine ⟨⟨trivial,by simp [construct,Wire.valid]⟩,?_,rfl⟩
    funext x
    simp [construct,Circuit.eval,bit,test]
    cases x i <;> simp
  | [i,j] => exact smallPair_correct i j r
  | [i,j,k] =>
    rw [construct]
    split
    · exact threeEqual_correct _ _ _ _ (by assumption)
    · apply assemble_realizes _ _ (by simp)
      simp only [List.length_cons,List.length_nil,bound,formula]
      split <;> omega
  | [i,j,k,l] =>
    rw [construct]
    split
    · exact fourEqual_correct i j k l r (by assumption)
    · apply assemble_realizes _ _ (by simp)
      simp only [List.length_cons,List.length_nil,bound,formula]
      split <;> split <;> (try split) <;> omega
  | i::j::k::l::m::s =>
    apply assemble_realizes i r (s := j::k::l::m::s) (by simp)
    exact (bound_large (by simp) _).symm

theorem upper_bound (s : List Nat) (r : Nat) :
    Cost (inputs s) (test s r) (bound s.length r) := by
  obtain ⟨hv,he,hn⟩ := construct_correct s r
  exact cost_iff_circuit.mpr ⟨_,hv,Nat.le_of_eq hn,he⟩

end Mod4B2
