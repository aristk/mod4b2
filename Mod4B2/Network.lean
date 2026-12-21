import Mod4B2.Circuits

set_option autoImplicit false

namespace Mod4B2

/-!
# Concrete circuits

The first instruction in the list is the last one executed.
The reference prev 0 means the most recent preceding gate, prev 1
the one before it, and so on. This convention lets a block be added
without renumbering earlier gates. The evaluation uses a stack of
previously computed bits, so that each gate is evaluated just once.
-/

inductive Wire where
  | low
  | input (i : Nat)
  | prev (j : Nat)
  deriving Repr, DecidableEq

structure Instruction where
  left : Wire
  right : Wire
  op : Op

abbrev Net := List Instruction

def Wire.read (x : Input) (stack : List Bool) : Wire → Bool
  | .low => false
  | .input i => x i
  | .prev j => stack[j]?.getD false

def execute (x : Input) : Net → List Bool
  | [] => []
  | g::C =>
    let stack := execute x C
    g.op (g.left.read x stack) (g.right.read x stack) :: stack

def Wire.valid (s : List Nat) (n : Nat) : Wire → Prop
  | .low => True
  | .input i => i ∈ s
  | .prev j => j < n

def validNet (s : List Nat) : Net → Prop
  | [] => True
  | g::C => validNet s C ∧ g.left.valid s C.length ∧ g.right.valid s C.length

/-- Value of a particular wire at the end of a block. -/
def value (C : Net) (w : Wire) : Signal := fun x => w.read x (execute x C)

structure Circuit where
  gates : Net
  output : Wire
  readout : Bool → Bool := id

def Circuit.size (B : Circuit) := B.gates.length

def Circuit.valid (B : Circuit) (s : List Nat) :=
  validNet s B.gates ∧ B.output.valid s B.size

def Circuit.eval (B : Circuit) : Signal := fun x => B.readout (value B.gates B.output x)

variable {s d : List Nat} {C : Net} {u : Wire} {g : Instruction} {x : Input} {i j : Nat}

@[simp] theorem value_low (C : Net) : value C .low = zero := rfl
@[simp] theorem value_input (C : Net) (i : Nat) : value C (.input i) = bit i := rfl

@[simp] theorem value_top (g : Instruction) (C : Net) (x : Input) :
    value (g::C) (.prev 0) x = g.op (value C g.left x) (value C g.right x) := rfl

@[simp] theorem value_earlier (g : Instruction) (C : Net) (j : Nat) (x : Input) :
    value (g::C) (.prev (j+1)) x = value C (.prev j) x := rfl

theorem Wire.valid.mono (h : u.valid s i) (hs : s ⊆ d) : u.valid d i := by
  cases u with
  | input j => exact hs h
  | low => trivial
  | prev _ => exact h

theorem validNet.mono (h : validNet s C) (hs : s ⊆ d) : validNet d C := by
  induction C with
  | nil => trivial
  | cons g C ih => exact ⟨ih h.1,h.2.1.mono hs,h.2.2.mono hs⟩

/-- Replace relative gate references by the functions on their wires. -/
def instructionGate (C : Net) (g : Instruction) : Gate :=
  ⟨value C g.left,value C g.right,g.op⟩

def expand : Net → Program
  | [] => []
  | g::C => expand C ++ [instructionGate C g]

@[simp] theorem expand_length (C : Net) : (expand C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g C ih => simp [expand,ih]

theorem wire_available (h : u.valid s C.length) : reach (inputs s) (expand C) (value C u) := by
  induction C generalizing u with
  | nil =>
    cases u with
    | low => exact .inl (.inl rfl)
    | input i => exact .inl (bit_mem h)
    | prev j => exact False.elim (Nat.not_lt_zero _ h)
  | cons g C ih =>
    rw [expand,reach_append]
    cases u with
    | low => exact .inl (.inl (.inl rfl))
    | input i => exact .inl (.inl (bit_mem h))
    | prev j =>
      cases j with
      | zero => exact in_reach (g := instructionGate C g) List.mem_cons_self
      | succ j => exact .inl (ih (u := .prev j) (Nat.lt_of_succ_lt_succ h))

theorem validNet.legal (h : validNet s C) : Legal (inputs s) (expand C) := by
  induction C with
  | nil => trivial
  | cons g C ih =>
    rw [expand,legal_append]
    exact ⟨ih h.1,⟨wire_available h.2.1,wire_available h.2.2⟩,trivial⟩

theorem Circuit.computes {B : Circuit} (h : B.valid s) :
    Computes (inputs s) (expand B.gates) B.eval :=
  ⟨h.1.legal,_,wire_available h.2,B.readout,fun _ => rfl⟩

/-- Every available signal also has a concrete address. -/
def Addresses (s : List Nat) (C : Net) (S : Pool) :=
  ∀ w, S w → ∃ u : Wire, u.valid s C.length ∧ value C u = w

def Wire.lift : Wire → Wire
  | .prev j => .prev (j+1)
  | w => w

theorem Wire.valid.lift {n : Nat} (h : u.valid s n) : u.lift.valid s (n+1) := by
  cases u with
  | low => trivial
  | input _ => exact h
  | prev _ => exact Nat.succ_lt_succ h

theorem value_lift (C : Net) (g : Instruction) (u : Wire) :
    value (g::C) u.lift = value C u := by
  cases u <;> rfl

theorem name_inputs (s : List Nat) : Addresses s [] (inputs s) := by
  rintro w (rfl | ⟨i,hi,rfl⟩)
  · exact ⟨.low,trivial,rfl⟩
  · exact ⟨.input i,hi,rfl⟩

theorem Legal.addresses {S : Pool} {D : Program} (h : Legal S D)
    (hv : validNet s C) (ha : Addresses s C S) :
    ∃ B, validNet s B ∧ B.length = C.length + D.length ∧ Addresses s B (reach S D) := by
  induction D generalizing C S with
  | nil => exact ⟨C,hv,rfl,by rw [reach_nil]; exact ha⟩
  | cons a D ih =>
    obtain ⟨p,hp,ep⟩ := ha _ h.1.1
    obtain ⟨q,hq,eq⟩ := ha _ h.1.2
    let b : Instruction := ⟨p,q,a.op⟩
    have h' : Addresses s (b::C) (put S a.out) := by
      rintro w (hw|rfl)
      · obtain ⟨u,hu,eu⟩ := ha w hw
        exact ⟨u.lift,hu.lift,(value_lift _ _ _).trans eu⟩
      · exact ⟨.prev 0,Nat.zero_lt_succ _,by
          funext x
          rw [value_top]
          simp only [b,ep,eq,Gate.out]⟩
    obtain ⟨B,hB,hn,he⟩ := ih (C := b::C) h.2 ⟨hv,hp,hq⟩ h'
    exact ⟨B,hB,by rw [hn]; simp only [List.length_cons]; omega,by rw [reach_cons]; exact he⟩

theorem Computes.circuit {D : Program} {f : Signal} (h : Computes (inputs s) D f) :
    ∃ B : Circuit, B.valid s ∧ B.size = D.length ∧ B.eval = f := by
  obtain ⟨C,hC,hn,ha⟩ := h.legal.addresses (s := s) (C := []) trivial (name_inputs _)
  obtain ⟨w,hw,q,hq⟩ := h.result
  obtain ⟨p,hp,he⟩ := ha w hw
  refine ⟨⟨C,p,q⟩,⟨hC,hp⟩,by simpa [Circuit.size] using hn,?_⟩
  funext x
  exact (congrArg q (congrFun he x)).trans (hq x).symm

theorem cost_iff_circuit {f : Signal} {n : Nat} :
    Cost (inputs s) f n ↔ ∃ B : Circuit, B.valid s ∧ B.size ≤ n ∧ B.eval = f := by
  constructor
  · rintro ⟨D,hD,hn⟩
    obtain ⟨B,hB,hk,he⟩ := hD.circuit
    exact ⟨B,hB,hk.symm ▸ hn,he⟩
  · rintro ⟨B,hB,hn,rfl⟩
    exact ⟨_,B.computes hB,by rw [expand_length]; exact hn⟩

end Mod4B2
