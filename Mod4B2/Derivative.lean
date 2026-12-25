import Mod4B2.Path

set_option autoImplicit false

namespace Mod4B2

/-!
# Boolean differentiation along a private path

A gate on a path passes both values of its first argument or blocks
one of them depending on its side input. The first gate with a blocking
value costs nothing in the derivative circuit because the incoming
derivative is one. The first gate which never blocks also costs nothing:
its side signal already reveals the low cofactor. Every later gate which
never blocks adds its side signal to that cofactor, which takes one gate.

On assignments where the derivative is one, a blocking gate has a
fixed side input. Consequently the path value there is constant up
to the first gate which never blocks, and afterwards it is revealed by
a signal available in the derivative circuit.
-/

def base (i : Nat) (w : Signal) : Signal := w ∘ setBit i false

def deriv (i : Nat) (w : Signal) : Signal :=
  fun x => w (setBit i false x) ^^ w (setBit i true x)

/-- A possible witness for the variation of the low cofactor. -/
def Controls (i : Nat) (w v : Signal) : Prop :=
  ∀ x y, deriv i w x = true → deriv i w y = true → v x = v y → base i w x = base i w y

/-- A signal that equals the low cofactor wherever the derivative is one. -/
def Reveals (i : Nat) (w v : Signal) : Prop :=
  ∀ x, deriv i w x = true → v x = base i w x

/-- The budget records a saving of a for the first blocking gate and of k
for the first gate which never blocks. Before such a gate the low cofactor
is constant where the derivative is one. After it some available signal
reveals the cofactor. -/
structure Track (T : Pool) (i : Nat) (w : Signal) (a k : Nat) : Prop where
  diff : Free T (deriv i w)
  initial : a = 0 → ∀ x, deriv i w x = true
  small : k ≤ 1
  flat : k = 0 → Controls i w zero
  one : k = 1 → ∃ v, Free T v ∧ Reveals i w v

variable {i a k : Nat} {S T U : Pool} {u v w f : Signal} {C : Program} {o : Op}

theorem derivative_formula (p q b : Bool) (o : Op) :
    (o p b ^^ o q b) = ((p ^^ q) && (o false b ^^ o true b)) := by
  exact unary_difference (fun a => o a b) p q

theorem Blind.base (h : Blind i v) (x : Input) :
    v (setBit i true x) = Mod4B2.base i v x :=
  h _ _ (fun j hj => by simp only [setBit_ne hj])

theorem derive (ho : ∀ z, w z = o (u z) (v z)) (hb : Blind i v) (x : Input) :
    deriv i w x = (deriv i u x && (o false (base i v x) ^^ o true (base i v x))) := by
  simp only [deriv,ho,hb.base x]
  exact derivative_formula _ _ _ _

theorem passes (ho : ∀ z, w z = o (u z) (v z)) (hb : Blind i v) (x : Input)
    (hx : deriv i w x = true) : deriv i u x = true := by
  rw [derive ho hb,Bool.and_eq_true_iff] at hx
  exact hx.1

theorem Reveals.controls (h : Reveals i w v) : Controls i w v :=
  fun x y hx hy he => ((h x hx).symm.trans he).trans (h y hy)

theorem Track.mono (h : Track T i w a k) (hs : ∀ z, T z → U z) : Track U i w a k := by
  refine ⟨h.diff.mono hs,h.initial,h.small,h.flat,?_⟩
  intro hk
  obtain ⟨v,hv,he⟩ := h.one hk
  exact ⟨v,hv.mono hs,he⟩

theorem Track.start (i : Nat) (T : Pool) (ht : T zero) : Track T i (bit i) 0 0 := by
  have he : ∀ x, deriv i (bit i) x = true := by simp [deriv,bit]
  exact ⟨⟨zero,ht,fun _ => true,he⟩,fun _ => he,by simp,fun _ _ _ _ _ _ => by
    simp [base,bit],by simp⟩

def Total (o : Op) := ∀ b, (o false b ^^ o true b) = true

theorem Free.combine (hu : Free T u) (hv : Free T v) (hb : Binary u v w) : Cost T w 1 := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨x,hx,q,hq⟩ := hu
  obtain ⟨y,hy,r,hr⟩ := hv
  have he : Binary x y w := ⟨fun a b => p (q a) (r b),fun z => by rw [hp,hq,hr]⟩
  exact he.cost hx hy

/-- The first gate which never blocks. Its side signal reveals the cofactor,
since before it the cofactor is constant where the derivative is one. -/
theorem Track.first (h : Track T i u a 0) (ho : ∀ z, w z = o (u z) (v z))
    (hb : Blind i v) (hv : Free T (base i v)) (ht : Total o) :
    Track T i w a 1 := by
  have he : deriv i w = deriv i u := by funext x; rw [derive ho hb,ht,Bool.and_true]
  obtain ⟨c,hc⟩ : ∃ c, ∀ x, deriv i u x = true → base i u x = c := by
    by_cases hx : ∃ x, deriv i u x = true
    · obtain ⟨x0,hx0⟩ := hx
      exact ⟨base i u x0,fun x hx => h.flat rfl x x0 hx hx0 rfl⟩
    · exact ⟨false,fun x hx' => absurd ⟨x,hx'⟩ hx⟩
  refine ⟨he.symm ▸ h.diff,fun ha => by rw [he]; exact h.initial ha,by omega,by simp,?_⟩
  intro _
  refine ⟨fun x => o c (base i v x),hv.unary (o c) (fun _ => rfl),?_⟩
  intro x hx
  rw [he] at hx
  show o c (base i v x) = base i w x
  rw [← hc x hx]
  exact (ho _).symm

/-- A later gate which never blocks adds its side signal to the cofactor. -/
theorem Track.pass (h : Track T i u a 1) (ho : ∀ z, w z = o (u z) (v z))
    (hb : Blind i v) (hv : Free T (base i v)) (ht : Total o) :
    ∃ D, Legal T D ∧ D.length ≤ 1 ∧ Track (reach T D) i w a 1 := by
  have he : deriv i w = deriv i u := by funext x; rw [derive ho hb,ht,Bool.and_true]
  obtain ⟨c,hc,hr⟩ := h.one rfl
  have hp : Binary c (base i v) (fun x => o (c x) (base i v x)) := ⟨o,fun _ => rfl⟩
  obtain ⟨D,hD,hn⟩ := hc.combine hv hp
  refine ⟨D,hD.legal,hn,?_⟩
  have h' := h.mono (U := reach T D) (fun _ hx => .inl hx)
  refine ⟨he.symm ▸ h'.diff,fun ha => by rw [he]; exact h'.initial ha,by omega,by simp,
    fun _ => ⟨_,hD.result,?_⟩⟩
  intro x hx
  rw [he] at hx
  show o (c x) (base i v x) = base i w x
  rw [hr x hx]
  exact (ho _).symm

theorem Controls.block (h : Controls i u f) (ho : ∀ z, w z = o (u z) (v z))
    (hb : Blind i v) (ht : ¬ Total o) : Controls i w f := by
  intro x y hx hy hf
  have hu := h _ _ (passes ho hb _ hx) (passes ho hb _ hy) hf
  have hv : base i v x = base i v y := by
    rw [derive ho hb,Bool.and_eq_true_iff] at hx hy
    exact Classical.byContradiction fun e => ht (bool_both e hx.2 hy.2)
  exact (ho _).trans ((op_congr o hu hv).trans (ho _).symm)

theorem Reveals.block (h : Reveals i u f) (ho : ∀ z, w z = o (u z) (v z))
    (hb : Blind i v) (ht : ¬ Total o) : ∃ b, Reveals i w (fun x => o (f x) b) := by
  obtain ⟨b0,hb0⟩ : ∃ b, ¬ (o false b ^^ o true b) = true := Classical.not_forall.mp ht
  refine ⟨!b0,?_⟩
  intro x hx
  have hu := passes ho hb x hx
  rw [derive ho hb,Bool.and_eq_true_iff] at hx
  have hv : base i v x = !b0 := by
    cases b0 <;> cases hh : base i v x <;> simp_all
  show o (f x) (!b0) = base i w x
  rw [h x hu,← hv]
  exact (ho _).symm

theorem Track.block (h : Track T i u a k) (ho : ∀ z, w z = o (u z) (v z))
    (hb : Blind i v) (ht : ¬ Total o) (hf : Free T (deriv i w)) :
    Track T i w 1 k := by
  refine ⟨hf,by simp,h.small,fun hk => (h.flat hk).block ho hb ht,?_⟩
  intro hk
  obtain ⟨z,hz,hc⟩ := h.one hk
  obtain ⟨b,hb'⟩ := hc.block ho hb ht
  exact ⟨_,hz.unary (fun a => o a b) (fun _ => rfl),hb'⟩

theorem Track.gate (h : Track T i u a k) (hg : Binary u v w) (hb : Blind i v)
    (hv : Free T (base i v)) :
    ∃ D j l, Legal T D ∧ Track (reach T D) i w j l ∧ D.length+j+l ≤ a+k+1 := by
  obtain ⟨o,ho⟩ := hg
  by_cases ht : Total o
  · by_cases hk : k = 0
    · subst hk
      exact ⟨[],a,1,trivial,by rw [reach_nil]; exact h.first ho hb hv ht,by simp⟩
    have hk1 : k = 1 := by have := h.small; omega
    subst hk1
    obtain ⟨D,hD,hn,ht'⟩ := h.pass ho hb hv ht
    exact ⟨D,a,1,hD,ht',by omega⟩
  by_cases ha : a = 0
  · have hf : Free T (deriv i w) := by
      apply hv.unary (fun b => o false b ^^ o true b)
      intro x
      rw [derive ho hb,h.initial ha,Bool.true_and]
    exact ⟨[],1,k,trivial,by rw [reach_nil]; exact h.block ho hb ht hf,by simp; omega⟩
  have hp : Binary (deriv i u) (base i v) (deriv i w) :=
    ⟨fun d b => d && (o false b ^^ o true b),derive ho hb⟩
  obtain ⟨D,hD,hn⟩ := h.diff.combine hv hp
  have h' := h.mono (U := reach T D) (fun _ hx => .inl hx)
  exact ⟨D,1,k,hD.legal,h'.block ho hb ht hD.result,by omega⟩

theorem Track.output (h : Track T i u a k) (hu : Unary u f) (hn : ¬ Fixed f) :
    Track T i f a k := by
  obtain ⟨p,hp⟩ := hu
  have hdiff : p false ≠ p true := by
    intro e
    exact hn ⟨p false,fun z => by rw [hp]; cases u z <;> simp [e]⟩
  have eq : ∀ b c, (p b ^^ p c) = (b ^^ c) := by
    intro b c
    have hflip : (p false ^^ p true) = true := by rw [Bool.eq_not_of_ne hdiff,Bool.not_xor_self]
    rw [unary_difference,hflip,Bool.and_true]
  have he : deriv i f = deriv i u := by funext x; simp only [deriv,hp,eq]
  have lift : ∀ v, Controls i u v → Controls i f v := by
    intro v hv x y hx hy hx'
    rw [he] at hx hy
    exact (hp _).trans ((congrArg p (hv x y hx hy hx')).trans (hp _).symm)
  have lift' : ∀ v, Reveals i u v → Reveals i f (fun x => p (v x)) := by
    intro v hv x hx
    rw [he] at hx
    show p (v x) = base i f x
    rw [hv x hx]
    exact (hp _).symm
  refine ⟨he.symm ▸ h.diff,fun ha => by rw [he]; exact h.initial ha,h.small,
    fun hk => lift _ (h.flat hk),?_⟩
  intro hk
  obtain ⟨v,hv,hc⟩ := h.one hk
  exact ⟨_,hv.unary p (fun _ => rfl),lift' _ hc⟩

end Mod4B2
