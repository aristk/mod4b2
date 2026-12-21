import Mod4B2.Binary
import Mod4B2.Essential

set_option autoImplicit false

namespace Mod4B2

/-!
# Three-variable obstructions

A two-gate computation on three inputs must pass one pair through a
single bit. Three distinct residual functions of the remaining input
rule this out. We will apply the same observation to different choices
of coordinates.
-/

abbrev Ternary := Bool → Bool → Bool → Bool

def Irreducible (F : Ternary) : Prop :=
  ∀ p o : Op, (∀ a b c, F a b c = o (p a b) c) → False

def Rigid (F : Ternary) : Prop :=
  Irreducible F ∧ Irreducible (fun a c b => F a b c) ∧ Irreducible (fun b c a => F a b c)

theorem three_residuals {F : Ternary} (a b c d e g x y z : Bool)
    (h1 : F a b x ≠ F c d x) (h2 : F a b y ≠ F e g y)
    (h3 : F c d z ≠ F e g z) : Irreducible F := by
  intro p o ho
  rcases two_values (p a b) (p c d) (p e g) with h|h|h
  · exact h1 (by rw [ho,ho,h])
  · exact h2 (by rw [ho,ho,h])
  · exact h3 (by rw [ho,ho,h])

theorem Rigid.lower {F : Ternary} (h : Rigid F) {x y w f : Signal}
    (point : Bool → Bool → Bool → Input)
    (hx : ∀ a b c, x (point a b c) = a)
    (hy : ∀ a b c, y (point a b c) = b)
    (hw : ∀ a b c, w (point a b c) = c)
    (hf : ∀ a b c, f (point a b c) = F a b c) :
    ¬ Cost (scope [x,y,w]) f 2 := by
  intro hc
  rcases two_gate_split hc with ⟨p,o,ho⟩|⟨p,o,ho⟩|⟨p,o,ho⟩
  · exact h.1 p o fun a b c => by simp only [← hf,ho,hx,hy,hw]
  · exact h.2.1 p o fun a c b => by simp only [← hf,ho,hx,hy,hw]
  · exact h.2.2 p o fun b c a => by simp only [← hf,ho,hx,hy,hw]

def blank : Input := fun _ => false
def unitAt (i : Nat) : Input := setBit i true blank
def triple (i j k : Nat) (a b c : Bool) : Input :=
  setBit i a (setBit j b (setBit k c blank))

variable {i j k : Nat} {s : List Nat} {g : Gate} {C : Program}

theorem triple_bits (hs : [i,j,k].Nodup) (a b c : Bool) :
    triple i j k a b c i = a ∧ triple i j k a b c j = b ∧ triple i j k a b c k = c := by
  simp at hs
  obtain ⟨⟨h1,h2⟩,h3⟩ := hs
  simp only [triple,setBit_eq,setBit_ne (Ne.symm h1),setBit_ne (Ne.symm h2),
    setBit_ne (Ne.symm h3),and_self]

theorem triple_count (hs : [i,j,k].Nodup) (a b c : Bool) :
    [i,j,k].countP (triple i j k a b c) = a.toNat + b.toNat + c.toNat := by
  obtain ⟨ha,hb,hc⟩ := triple_bits hs a b c
  simp only [count_cons,ha,hb,hc,List.countP_nil]
  omega

theorem list_three (hl : s.length = 3) : ∃ i j k, s = [i,j,k] := by
  match s with
  | [i,j,k] => exact ⟨i,j,k,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

/-- h = false gives exactly one. h = true gives at most one. -/
def lowWeight (s : List Nat) (h : Bool) : Signal :=
  fun x => decide (s.countP x = 1) || (h && decide (s.countP x = 0))

def atMostOne (s : List Nat) : Signal := lowWeight s true

theorem lowWeight_false (hl : s.length = 3) : lowWeight s false = test s 1 := by
  funext x
  have hw : s.countP x ≤ s.length := List.countP_le_length
  simp [lowWeight,test,Nat.mod_eq_of_lt (show s.countP x < 4 by omega)]

theorem lowWeight_perm {d : List Nat} (hp : s.Perm d) (h : Bool) :
    lowWeight s h = lowWeight d h := by
  funext x
  simp only [lowWeight,hp.countP_eq]

theorem atMostOne_iff (s : List Nat) (x : Input) :
    atMostOne s x = true ↔ s.countP x ≤ 1 := by
  simp only [atMostOne,lowWeight,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- Coordinates a, b = a XOR the second input, c. -/
def twisted (h : Bool) : Ternary :=
  fun a b c => if b then !c else (!a && (h || c))

theorem twisted_rigid (h : Bool) : Rigid (twisted h) := by
  constructor
  · -- Three columns are h OR c, NOT c and zero.
    apply three_residuals false false false true true false true true false <;> simp [twisted]
  constructor
  · -- The remaining input is b. We get NOT b, b and zero.
    apply three_residuals false true true false true true false false true <;> simp [twisted]
  · -- The remaining input is a. We get NOT a, one and zero.
    apply three_residuals false true true false true true true false false <;> simp [twisted]

variable {f : Signal}

theorem Takes.left (ht : Takes g (bit i) (bit j)) : g.Reads (bit i) :=
  ht.elim (fun h => .inl h.1) (fun h => .inr h.2)

theorem Takes.right (ht : Takes g (bit i) (bit j)) : g.Reads (bit j) :=
  ht.elim (fun h => .inr h.2) (fun h => .inl h.1)

theorem Minimum.single_side (h : Minimum (inputs s) f (g::C))
    (ht : Takes g (bit i) (bit j)) (ha : Avoids C (bit j))
    (hv : ∀ b, ∃ x y, x i = b ∧ y i = b ∧ Except j x y ∧ f x ≠ f y) :
    ∃ p, ∀ x, g.out x = ((x i ^^ x j) ^^ p) := by
  rcases h.kind List.mem_cons_self ht.left with ⟨p,hp⟩|⟨b,c,hb⟩
  · refine ⟨p,fun x => ?_⟩
    rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp only [Gate.out,h1,h2,hp,bit]
    · simp only [Gate.out,h1,h2,hp,bit,Bool.xor_comm (x j)]
  obtain ⟨x,y,hx,hy,hxy,hn⟩ := hv b
  apply False.elim
  apply hn
  apply h.rest.toComputes.agree (fun w => w = bit j)
  · rintro w ((rfl|⟨k,_,rfl⟩)|rfl) he
    · rfl
    · exact hxy k (fun e => he (congrArg bit e))
    · exact (hb x hx).trans (hb y hy).symm
  · intro a hu hl hr _
    exact op_congr a.op (hl fun e => ha a hu (.inl e)) (hr fun e => ha a hu (.inr e))
  · rintro _ rfl
    exact h.not_unary (h.legal.1.mem ht.right)

theorem triple_except (i j k : Nat) (a c : Bool) :
    Except j (triple i j k a false c) (triple i j k a true c) := by
  intro w hw
  by_cases e : w = i
  · simp [triple,e]
  simp only [triple,setBit_ne e,setBit_ne hw]

theorem lowWeight_side (hs : [i,j,k].Nodup) (h b : Bool) :
    ∃ x y, x i = b ∧ y i = b ∧ Except j x y ∧
      lowWeight [i,j,k] h x ≠ lowWeight [i,j,k] h y := by
  refine ⟨triple i j k b false (!b),triple i j k b true (!b),(triple_bits hs _ _ _).1,
    (triple_bits hs _ _ _).1,triple_except _ _ _ _ _,?_⟩
  simp only [lowWeight,triple_count hs]
  cases b <;> simp

theorem lowWeight_vital (hs : s.Nodup) (hl : s.length = 3) (h : Bool) :
    Vital s (lowWeight s h) := by
  intro j hj
  have he := List.perm_cons_erase hj
  have hen := he.length_eq
  rw [hl] at hen
  have hex : ∃ i k, s.erase j = [i,k] := by
    generalize s.erase j = L at *
    match L with
    | [i,k] => exact ⟨i,k,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hen
  obtain ⟨i,k,hik⟩ := hex
  rw [hik] at he
  have hp := he.trans (.swap _ _ _)
  rw [lowWeight_perm hp]
  obtain ⟨x,y,_,_,hm⟩ := lowWeight_side (hp.nodup_iff.mp hs) h false
  exact ⟨x,y,hm⟩

def parity2 (i j : Nat) : Signal := fun x => x i ^^ x j

theorem pair_to_coordinate (h : Minimum (inputs [i,j,k]) f (g::C))
    (ha : Avoids C (bit j)) (he : ∃ p, ∀ x, g.out x = ((x i ^^ x j) ^^ p)) :
    Cost (scope [bit i,parity2 i j,bit k]) f C.length := by
  obtain ⟨p,hp⟩ := he
  have hc : Computes (put (inputs [i,k]) g.out) C f := by
    refine ⟨h.rest.legal.replace ?_,?_⟩
    · rintro a hu w hr (hw|rfl)
      · left
        rcases hw with rfl|⟨b,hb,rfl⟩
        · exact .inl rfl
        apply bit_mem
        have hn : b ≠ j := fun e => ha a hu (e ▸ hr)
        simpa [hn] using hb
      · exact .inr rfl
    · obtain ⟨w,(hw|e)|hw,hq⟩ := h.rest.result
      · exact False.elim (h.not_unary hw hq)
      · exact ⟨w,.inl (.inr e),hq⟩
      · exact ⟨w,.inr hw,hq⟩
  apply hc.change
  rintro w ((rfl|⟨b,hb,rfl⟩)|rfl)
  · exact Free.of_mem (u := zero) (.inl rfl)
  · apply Free.of_mem (u := bit b)
    simp at hb
    rcases hb with rfl|rfl <;> simp [scope]
  · exact ⟨parity2 i j,.inr (by simp),fun a => a ^^ p,hp⟩

theorem twisted_lower (hs : [i,j,k].Nodup) (h : Bool) :
    ¬ Cost (scope [bit i,parity2 i j,bit k]) (lowWeight [i,j,k] h) 2 := by
  apply (twisted_rigid h).lower (fun a b c => triple i j k a (a ^^ b) c)
  · exact fun _ _ _ => (triple_bits hs _ _ _).1
  · intro a b c
    rw [parity2,(triple_bits hs _ _ _).1,(triple_bits hs _ _ _).2.1]
    exact xor_cancel_left _ _
  · exact fun _ _ _ => (triple_bits hs _ _ _).2.2
  · intro a b c
    rw [lowWeight,triple_count hs]
    cases b
    · have h1 : a.toNat + a.toNat + c.toNat = 1 ↔ a = false ∧ c = true := by
        rw [← Bool.toNat_eq_zero,← Bool.toNat_eq_one]
        omega
      apply Bool.eq_iff_iff.mpr
      simp [twisted,h1]
      constructor
      · rintro (⟨ha,hc⟩|⟨hh,ha,_⟩)
        · exact ⟨ha,.inr hc⟩
        · exact ⟨ha,.inl hh⟩
      · rintro ⟨ha,hh⟩
        by_cases hc : c = true
        · exact .inl ⟨ha,hc⟩
        · exact .inr ⟨hh.resolve_right hc,ha,Bool.eq_false_iff.mpr hc⟩
    · simp only [Bool.xor_true,bit_complement_sum,twisted,↓reduceIte]
      simp

/-- Exactly one and at most one both need four gates on three inputs. -/
theorem four_gates {h : Bool} (hs : s.Nodup) (hl : s.length = 3)
    (hc : Computes (inputs s) C (lowWeight s h)) : 4 ≤ C.length := by
  have hv := lowWeight_vital hs hl h
  obtain ⟨D,hm,hn⟩ := hc.cost.minimum
  by_cases hh : D.length ≤ 3
  · cases D with
    | nil => exact False.elim (hv.not_free hs (by omega) (by simpa using hm.result))
    | cons g D =>
      have hL := live_bits hm hs (fun _ hi => hv.used hm hi)
      obtain ⟨i,j,d,hp,ht,ha⟩ := hL.orient (by omega)
      have hd : d.length = 1 := by
        have := hp.length_eq
        simp only [List.length_cons] at this
        omega
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp hd
      have hs' := hp.nodup_iff.mp hs
      rw [inputs_perm hp,lowWeight_perm hp] at hm
      have he := hm.single_side ht ha (lowWeight_side hs' h)
      have hk := pair_to_coordinate hm ha he
      simp only [List.length_cons] at hh
      exact False.elim (twisted_lower hs' h (hk.weaken (by omega)))
  omega

end Mod4B2
