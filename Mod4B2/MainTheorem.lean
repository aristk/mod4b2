import Mod4B2.LowerBound
import Mod4B2.UpperBound

set_option autoImplicit false

namespace Mod4B2

/-!
# Exact circuit size of modulo-four predicates over the full binary basis

The public statements use finite bit strings and concrete circuits
whose operands are primary inputs or relative addresses of earlier
gates. Each binary operation costs one gate. Constants and negations
are free. All natural residues are reduced modulo four.
-/

/-- Hamming weight on a finite input word. -/
def weight {n : Nat} (x : Fin n → Bool) : Nat := (List.ofFn x).count true

/-- Recognize weight congruent to r modulo four. -/
def mod4 (n r : Nat) (x : Fin n → Bool) : Bool := decide (weight x % 4 = r % 4)

def pad {n : Nat} (x : Fin n → Bool) : Input :=
  fun i => if h : i < n then x ⟨i,h⟩ else false

def Circuit.run {n : Nat} (B : Circuit) (x : Fin n → Bool) := B.eval (pad x)

/-- A well-formed concrete circuit computing the function on every word. -/
def Implements (n r : Nat) (B : Circuit) : Prop :=
  B.valid (List.range n) ∧ ∀ x : Fin n → Bool, B.run x = mod4 n r x

/-- The executable construction. The input labels are 0 through n−1. -/
def build (n r : Nat) : Circuit := construct (List.range n) r

variable {n r : Nat} {B : Circuit}

theorem weight_on_range (n : Nat) (x : Input) :
    weight (n := n) (fun i => x i.val) = (List.range n).countP x := by
  have he : List.ofFn (fun i : Fin n => x i.val) = (List.range n).map x := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [weight,he,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro i _
  simp

theorem mod4_pad (r : Nat) (x : Fin n → Bool) :
    test (List.range n) r (pad x) = mod4 n r x := by
  have hx : (fun i : Fin n => pad x i.val) = x := by
    funext i
    simp [pad]
  rw [test,← weight_on_range,hx]
  rfl

theorem Implements.expand (h : Implements n r B) :
    Computes (inputs (List.range n)) (Mod4B2.expand B.gates) (test (List.range n) r) := by
  have hc := B.computes h.1
  have he : B.eval = test (List.range n) r := by
    funext x
    let y : Fin n → Bool := fun i => x i.val
    have hm : B.eval (pad y) = test (List.range n) r x := by
      change B.run y = _
      rw [h.2 y,mod4,test,← weight_on_range]
    rw [← hm]
    apply hc.agree (fun _ => False)
    · rintro w (rfl|⟨i,hi,rfl⟩) _
      · rfl
      · simp [bit,pad,List.mem_range.mp hi,y]
    · exact fun g _ hl hr _ => op_congr g.op (hl id) (hr id)
    · exact fun _ hh => hh.elim
  exact he ▸ hc

theorem build_correct (n r : Nat) : Implements n r (build n r) := by
  obtain ⟨hv,he,_⟩ := construct_correct (List.range n) r
  exact ⟨hv,fun x => (congrFun he _).trans (mod4_pad r x)⟩

theorem build_size (n r : Nat) : (build n r).size = bound n r := by
  simpa only [build,List.length_range] using (construct_correct (List.range n) r).2.2

theorem size_lower (h : Implements n r B) : bound n r ≤ B.size := by
  simpa only [List.length_range,expand_length,Circuit.size] using
    lower_bound List.nodup_range h.expand

/-- The construction is optimal, including all exceptional small sizes. -/
theorem optimal (n r : Nat) :
    Implements n r (build n r) ∧ (build n r).size = bound n r ∧
    ∀ B, Implements n r B → (build n r).size ≤ B.size :=
  ⟨build_correct n r,build_size n r,fun _ h => by rw [build_size]; exact size_lower h⟩

/-- The minimum is defined independently of the size formula. -/
theorem minimum_exists (n r : Nat) :
    ∃ B, Implements n r B ∧ ∀ D, Implements n r D → B.size ≤ D.size :=
  minimize (Implements n r) Circuit.size (build_correct n r)

noncomputable def complexity (n r : Nat) : Nat :=
  (Classical.choose (minimum_exists n r)).size

/-- Exact complexity for every input length and residue. -/
theorem exact_size (n r : Nat) : complexity n r = bound n r := by
  obtain ⟨hc,hm⟩ := Classical.choose_spec (minimum_exists n r)
  exact Nat.le_antisymm (by rw [← build_size]; exact hm _ (build_correct n r)) (size_lower hc)

/-- The closed form in the main theorem of the paper. -/
theorem main_theorem (n r : Nat) (hn : 5 ≤ n) :
    complexity n r = 5*n / 2 - 3 - (if n%4 = 2*r%4 then 1 else 0) := by
  rw [exact_size,bound_large hn]
  rfl

/-- The divisibility predicate. -/
theorem divisibility (n : Nat) (hn : 5 ≤ n) :
    complexity n 0 = 5*n / 2 - 3 - (if 4 ∣ n then 1 else 0) := by
  rw [main_theorem n 0 hn]
  simp [Nat.dvd_iff_mod_eq_zero]

end Mod4B2
