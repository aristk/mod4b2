import Mod4B2.Boolean

set_option autoImplicit false

namespace Mod4B2

/-!
# Straight-line circuits over the full binary basis

A wire is named by the Boolean function it computes. A use of a wire is
legal only if that function is a supplied input or is produced by a
strictly earlier gate. Equality of functions therefore justifies sharing.
The terminal wire may be complemented or replaced by a constant.
-/

abbrev Input := Nat → Bool
abbrev Signal := Input → Bool
abbrev Pool := Signal → Prop
abbrev Op := Bool → Bool → Bool

def bit (i : Nat) : Signal := fun x => x i
def zero : Signal := fun _ => false
def inputs (s : List Nat) : Pool := fun w => w = zero ∨ ∃ i ∈ s, w = bit i

theorem count_cons (i : Nat) (s : List Nat) (x : Input) :
    (i::s).countP x = s.countP x + (x i).toNat := by
  rw [List.countP_cons]
  cases x i <;> rfl

structure Gate where
  left : Signal
  right : Signal
  op : Op

abbrev Program := List Gate

namespace Gate

def out (g : Gate) : Signal := fun x => g.op (g.left x) (g.right x)
def Reads (g : Gate) (u : Signal) : Prop := g.left = u ∨ g.right = u

def Ready (g : Gate) (S : Pool) : Prop := S g.left ∧ S g.right

end Gate

def put (S : Pool) (u : Signal) : Pool := fun w => S w ∨ w = u

def reach (S : Pool) (C : Program) : Pool :=
  fun w => S w ∨ ∃ g ∈ C, w = g.out

/-- An arbitrary unary postprocessing of an available signal. -/
def Free (S : Pool) (f : Signal) : Prop :=
  ∃ w, S w ∧ ∃ q : Bool → Bool, ∀ x, f x = q (w x)

/-- Every pair of arguments was already available when its gate was added. -/
def Legal (S : Pool) : Program → Prop
  | [] => True
  | g :: C => g.Ready S ∧ Legal (put S g.out) C

structure Computes (S : Pool) (C : Program) (f : Signal) : Prop where
  legal : Legal S C
  result : Free (reach S C) f

def Cost (S : Pool) (f : Signal) (k : Nat) : Prop :=
  ∃ C : Program, Computes S C f ∧ C.length ≤ k

structure Minimum (S : Pool) (f : Signal) (C : Program) : Prop
    extends Computes S C f where
  optimal : ∀ D, Computes S D f → C.length ≤ D.length

variable {S T : Pool} {u w f : Signal} {C D : Program} {g : Gate}
variable {s : List Nat} {i : Nat} {k l : Nat}

theorem bit_mem (h : i ∈ s) : inputs s (bit i) := .inr ⟨i,h,rfl⟩

theorem bit_ne_zero (i : Nat) : bit i ≠ zero := by
  intro h
  have hh := congrFun h (fun _ => true)
  exact Bool.noConfusion hh

theorem bit_inj (h : bit i = bit k) : i = k := by
  have he := congrFun h (fun j => decide (i = j))
  simpa [bit] using he

theorem Gate.Ready.mem (h : g.Ready S) (hr : g.Reads u) : S u := by
  rcases hr with rfl | rfl
  · exact h.1
  · exact h.2

theorem put_mono (h : ∀ v, S v → T v) (u w) : put S u w → put T u w :=
  Or.imp (h _) id

@[simp] theorem reach_nil (S : Pool) : reach S [] = S := by
  funext w
  simp [reach]

theorem reach_cons (S : Pool) (g : Gate) (C : Program) :
    reach S (g :: C) = reach (put S g.out) C := by
  funext w
  simp [reach, put, or_assoc]

theorem reach_append (S : Pool) (C D : Program) :
    reach S (C ++ D) = reach (reach S C) D := by
  funext w
  simp [reach, or_and_right, exists_or, or_assoc]

theorem reach_mono (h : ∀ v, S v → T v) (C : Program) (w : Signal) :
    reach S C w → reach T C w := Or.imp (h _) id

theorem in_reach (hg : g ∈ C) : reach S C g.out :=
  .inr ⟨_,hg,rfl⟩

theorem Free.of_mem (h : S u) : Free S u := ⟨_,h,id,fun _ => rfl⟩

theorem Free.mono (h : Free S f) (ht : ∀ v, S v → T v) : Free T f := by
  obtain ⟨v,hv,q,e⟩ := h
  exact ⟨v,ht _ hv,q,e⟩

theorem Free.unary (h : Free S u) (p : Bool → Bool) (hp : ∀ x, f x = p (u x)) :
    Free S f := by
  obtain ⟨v,hv,q,e⟩ := h
  exact ⟨v,hv,p ∘ q,fun x => (hp x).trans (congrArg p (e x))⟩

theorem Free.cost (h : Free S f) : Cost S f 0 :=
  ⟨[], ⟨trivial,by simpa using h⟩, Nat.le_refl _⟩

theorem Cost.weaken (h : Cost S f k) (hle : k ≤ l) : Cost S f l := by
  obtain ⟨C,hC,hc⟩ := h
  exact ⟨C,hC,Nat.le_trans hc hle⟩

theorem Cost.step (hg : g.Ready S) (h : Cost (put S g.out) f k) :
    Cost S f (k+1) := by
  obtain ⟨C,⟨hc,ho⟩,hl⟩ := h
  exact ⟨g::C, ⟨⟨hg,hc⟩,by rw [reach_cons]; exact ho⟩,Nat.succ_le_succ hl⟩

theorem Legal.mono (h : Legal S C) (ht : ∀ v, S v → T v) : Legal T C := by
  induction C generalizing S T with
  | nil => trivial
  | cons g C ih =>
    exact ⟨⟨ht _ h.1.1,ht _ h.1.2⟩,ih h.2 (put_mono ht _)⟩

theorem legal_append : Legal S (C ++ D) ↔ Legal S C ∧ Legal (reach S C) D := by
  induction C generalizing S with
  | nil => simp [Legal]
  | cons g C ih => simp only [List.cons_append, Legal, ih, reach_cons, and_assoc]

theorem Legal.ready (h : Legal S C) (hg : g ∈ C) : g.Ready (reach S C) := by
  induction C generalizing S with
  | nil => contradiction
  | cons a C ih =>
    rw [reach_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨.inl (.inl h.1.1),.inl (.inl h.1.2)⟩
    exact ih h.2 hg

theorem Computes.mono (h : Computes S C f) (ht : ∀ v, S v → T v) : Computes T C f :=
  ⟨h.legal.mono ht,h.result.mono (reach_mono ht _)⟩

theorem Cost.mono (h : Cost S f k) (ht : ∀ v, S v → T v) : Cost T f k := by
  obtain ⟨C,hC,hl⟩ := h
  exact ⟨C,hC.mono ht,hl⟩

theorem Computes.cost (h : Computes S C f) : Cost S f C.length := ⟨C,h,Nat.le_refl _⟩

theorem Minimum.le (h : Minimum S f C) (hc : Cost S f k) : C.length ≤ k := by
  obtain ⟨D,hD,hl⟩ := hc
  exact Nat.le_trans (h.optimal D hD) hl

theorem minimize {α : Type} (P : α → Prop) (score : α → Nat) {a : α} (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → score b ≤ score c := by
  suffices ∀ n : Nat, ∀ x, P x → score x = n → ∃ b, P b ∧ ∀ c, P c → score b ≤ score c from
    this _ a ha rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx ex
    by_cases h : ∀ c, P c → score x ≤ score c
    · exact ⟨x,hx,h⟩
    apply Classical.byContradiction
    intro hn
    apply h
    intro c hc
    exact Nat.le_of_not_gt fun lt => hn (ih _ (ex ▸ lt) c hc rfl)

theorem Cost.minimum (h : Cost S f k) : ∃ C, Minimum S f C ∧ C.length ≤ k := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨C,hC,hsmall⟩ := minimize (fun C => Computes S C f) List.length hD
  exact ⟨C,⟨hC,hsmall⟩,Nat.le_trans (hsmall D hD) hd⟩

end Mod4B2
