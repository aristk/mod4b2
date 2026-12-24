import Mod4B2.Binary
import Mod4B2.Essential

set_option autoImplicit false

namespace Mod4B2

/-!
# Three-input circuits

Three distinct restrictions force the first gate to have a repeated
input. With three gates there is room for just one repeated read.
-/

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

theorem list_two {α : Type} {L : List α} (hl : L.length = 2) : ∃ a b, L = [a,b] := by
  match L with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at hl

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

theorem triple_except (i j k : Nat) (a c : Bool) :
    Except j (triple i j k a false c) (triple i j k a true c) := by
  intro w hw
  by_cases e : w = i
  · simp [triple,e]
  simp only [triple,setBit_ne e,setBit_ne hw]

variable {f q : Signal}

/-- Pair weights 0, 1, 2 induce three different functions of the last bit. -/
def ThreeRows (s : List Nat) (f : Signal) : Prop :=
  ∀ i j k, s.Perm [i,j,k] → ∃ a b c,
    f (triple i j k false false a) ≠ f (triple i j k false true a) ∧
    f (triple i j k false false b) ≠ f (triple i j k true true b) ∧
    f (triple i j k false true c) ≠ f (triple i j k true true c)

theorem lowWeight_rows (hs : s.Nodup) (h : Bool) : ThreeRows s (lowWeight s h) := by
  intro i j k hp
  rw [lowWeight_perm hp]
  exact ⟨true,true,false,by simp [lowWeight,triple_count (hp.nodup_iff.mp hs)]⟩

theorem ThreeRows.vital (h : ThreeRows s f) (hl : s.length = 3) : Vital s f := by
  intro j hj
  have he := List.perm_cons_erase hj
  have hd : (s.erase j).length = 2 := by rw [List.length_erase_of_mem hj,hl]
  obtain ⟨i,k,hik⟩ := list_two hd
  rw [hik] at he
  obtain ⟨a,_,_,ha,_⟩ := h i j k (he.trans (.swap _ _ _))
  exact ⟨_,_,triple_except _ _ _ _ _,ha⟩

theorem ThreeRows.collision (h : ThreeRows s f) (hs : s.Nodup) (hp : s.Perm [i,j,k])
    (hq : Binary (bit i) (bit j) q) :
    ∃ x y, q x = q y ∧ x k = y k ∧ f x ≠ f y := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := h _ _ _ hp
  obtain ⟨p,he⟩ := hq
  have ht := triple_bits (hp.nodup_iff.mp hs)
  have eval (u v w) : q (triple i j k u v w) = p u v := by
    rw [he,bit,bit,(ht _ _ _).1,(ht _ _ _).2.1]
  rcases two_values (p false false) (p false true) (p true true) with e|e|e
  · exact ⟨_,_,by rw [eval,eval,e],by rw [(ht _ _ _).2.2,(ht _ _ _).2.2],ha⟩
  · exact ⟨_,_,by rw [eval,eval,e],by rw [(ht _ _ _).2.2,(ht _ _ _).2.2],hb⟩
  · exact ⟨_,_,by rw [eval,eval,e],by rw [(ht _ _ _).2.2,(ht _ _ _).2.2],hc⟩

theorem ThreeRows.shape (h : ThreeRows s f) (hs : s.Nodup) (hl : s.length = 3)
    (hm : Minimum (inputs s) f C) (hn : C.length ≤ 3) :
    ∃ i j k g a b, s.Perm [i,j,k] ∧ C = [g,a,b] ∧ Takes g (bit i) (bit j) ∧
      Avoids [a,b] (bit j) ∧ Used [a,b] (bit i) := by
  have hv := h.vital hl
  cases C with
  | nil => exact False.elim (hv.not_free hs (by omega) (by simpa using hm.result))
  | cons g C =>
    have hu := fun i hi => hv.used hm (i := i) hi
    obtain ⟨i,j,d,hp,ht,ha⟩ := hm.orient hs hu (.inl (by omega))
    have hd := hp.length_eq
    simp only [List.length_cons] at hd
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
    have hr : Used C (bit i) := by
      apply Classical.byContradiction
      intro hi
      obtain ⟨x,y,hq,hk,hne⟩ := h.collision hs hp ht.binary
      apply hne
      rw [inputs_perm hp] at hm
      apply hm.only_pair (bit_mem (i := i) (by simp)) (bit_mem (i := j) (by simp))
        (fun a h r => hi ⟨a,h,r⟩) ha _ hq
      rintro w (rfl|⟨t,hm,rfl⟩) hw
      · rfl
      simp at hm
      rcases hm with rfl|rfl|rfl
      · exact False.elim (hw (.inl rfl))
      · exact False.elim (hw (.inr rfl))
      exact hk
    have := hm.extra_reads hs (by simp) hu (L := [bit i]) (by simp)
      (by simpa using ht.left.repeat hr)
    simp only [List.length_cons,List.length_nil] at hn this
    obtain ⟨a,b,rfl⟩ := list_two (show C.length = 2 by omega)
    exact ⟨i,j,k,g,a,b,hp,rfl,ht,ha,hr⟩

theorem Minimum.single_side (h : Minimum (inputs s) f (g::C))
    (ht : Takes g (bit i) (bit j)) (ha : Avoids C (bit j))
    (hv : ∀ b, ∃ x y, x i = b ∧ y i = b ∧ Except j x y ∧ f x ≠ f y) :
    ∃ p, ∀ x, g.out x = ((x i ^^ x j) ^^ p) := by
  rcases h.kind List.mem_cons_self ht.left with hp|⟨b,c,hb⟩
  · exact ht.parity hp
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

theorem lowWeight_side (hs : [i,j,k].Nodup) (h b : Bool) :
    ∃ x y, x i = b ∧ y i = b ∧ Except j x y ∧
      lowWeight [i,j,k] h x ≠ lowWeight [i,j,k] h y := by
  refine ⟨triple i j k b false (!b),triple i j k b true (!b),(triple_bits hs _ _ _).1,
    (triple_bits hs _ _ _).1,triple_except _ _ _ _ _,?_⟩
  simp only [lowWeight,triple_count hs]
  cases b <;> simp

abbrev early (i j k : Nat) (q : Signal) := put (inputs [i,j,k]) q

theorem early_options {w : Signal} (h : early i j k q w) :
    w = zero ∨ w = bit i ∨ w = bit j ∨ w = bit k ∨ w = q := by
  rcases h with (rfl|⟨a,ha,rfl⟩)|rfl
  · exact .inl rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp
  · exact .inr (.inr (.inr (.inr rfl)))

variable {a b : Gate} {h : Bool}

private theorem lowWeight_face (hs : [i,j,k].Nodup) (h z : Bool) :
    ¬ Free (inputs [j,k]) (lowWeight [i,j,k] h ∘ setBit i z) := by
  have keep (x : Input) (hx : x i = z) : setBit i z x = x := by
    funext l
    by_cases e : l = i
    · simp [e,hx]
    exact setBit_ne e _ _
  have vital : Vital [j,k] (lowWeight [i,j,k] h ∘ setBit i z) := by
    have aux (u v : Nat) (hp : [i,j,k].Perm [i,u,v]) :
        ∃ x y, Except u x y ∧
          (lowWeight [i,j,k] h ∘ setBit i z) x ≠ (lowWeight [i,j,k] h ∘ setBit i z) y := by
      obtain ⟨x,y,hx,hy,he,hn⟩ := lowWeight_side (hp.nodup_iff.mp hs) h z
      exact ⟨x,y,he,by simpa only [Function.comp_apply,keep x hx,keep y hy,lowWeight_perm hp] using hn⟩
    intro u hu
    simp at hu
    rcases hu with rfl|rfl
    · exact aux _ _ (.refl _)
    · exact aux _ _ ((List.Perm.swap _ _ _).cons i)
  exact vital.not_free (List.nodup_cons.mp hs).2 (by simp)

private theorem second_parity (hs : [i,j,k].Nodup)
    (hm : Minimum (inputs [i,j,k]) (lowWeight [i,j,k] h) [g,a,b])
    (ht : Takes g (bit i) (bit j)) {t : Gate} (ht' : t ∈ [a,b]) (hr : t.Reads (bit i)) :
    t.Parity := by
  have hn : t ≠ g := fun e => (List.nodup_cons.mp hm.nodup).1 (e ▸ ht')
  apply hm.parity_of_two (by simp) (List.mem_cons_of_mem _ ht') List.mem_cons_self hn hr ht.left
  · intro z
    obtain ⟨D,hD,hl⟩ := hm.toComputes.restrict (sim_single (.refl [i,j,k]) z)
    have hd : D ≠ [] := by
      rintro rfl
      exact lowWeight_face hs h z (by simpa using hD.result)
    have := List.length_pos_iff.mpr hd
    simp only [List.length_cons,List.length_nil] at hl
    omega
  · exact fun z hx => lowWeight_face hs h z (hx.free (u := zero) (.inl rfl))

private theorem three_impossible (hs : [i,j,k].Nodup)
    (hm : Minimum (inputs [i,j,k]) (lowWeight [i,j,k] h) [g,a,b])
    (ht : Takes g (bit i) (bit j)) (ha : Avoids [a,b] (bit j)) (hr : Used [a,b] (bit i)) :
    False := by
  obtain ⟨p,hp⟩ := hm.single_side ht ha (lowWeight_side hs h)
  obtain ⟨v,hv,hb,hf⟩ := hm.rest.last_side
  have bits := triple_bits hs
  by_cases hx : v = bit i
  · -- The final XOR distinguishes 100 and 010, but their weights agree.
    subst v
    let x := triple i j k true false false
    let y := triple i j k false true false
    have same (u) (hu : a.Reads u) : u x = u y := by
      rcases early_options (hm.rest.legal.1.mem hu) with rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact False.elim (hm.rest.independent hf hu)
      · exact False.elim (ha _ (by simp) hu)
      · exact (bits _ _ _).2.2.trans (bits _ _ _).2.2.symm
      · simp [hp,x,y,(bits _ _ _).1,(bits _ _ _).2.1]
    have he : a.out x = a.out y := op_congr a.op (same _ (.inl rfl)) (same _ (.inr rfl))
    obtain ⟨r,hb'⟩ := hb.parity (second_parity hs hm ht (by simp) hb.right)
    obtain ⟨o,ho⟩ := hm.rest.rest.final.reverse
      (fun hc => hm.not_free (hc.free (u := zero) (.inl rfl)))
    have eq : b.out x = b.out y := by simp [ho,x,y,lowWeight,triple_count hs]
    rw [hb',hb',he] at eq
    simp [bit,x,y,(bits _ _ _).1] at eq
  have hi : a.Reads (bit i) := by
    obtain ⟨t,ht',ht''⟩ := hr
    simp at ht'
    rcases ht' with rfl|rfl
    · exact ht''
    have e := (hb.cases ht'').resolve_right (Ne.symm hx)
    exact False.elim (hm.rest.fresh (Free.of_mem (.inl (e ▸ bit_mem (by simp)))))
  obtain ⟨u,hu,hu',hne⟩ := hm.rest.other_side hi
  obtain ⟨r,he⟩ := hu'.parity (second_parity hs hm ht (by simp) hi)
  rcases early_options hu with rfl|rfl|rfl|rfl|rfl
  · exact hm.rest.not_fixed_arg hu'.right ⟨false,fun _ => rfl⟩
  · contradiction
  · exact ha _ (by simp) hu'.right
  · -- Both remaining signals are unchanged by complementing all three bits.
    let x := triple i j k false false true
    let y := triple i j k true true false
    have e : v x = v y := by
      rcases early_options hv with rfl|rfl|rfl|rfl|rfl
      · rfl
      · contradiction
      · exact False.elim (ha _ (by simp) hb.right)
      · exact False.elim (hm.rest.independent hf hu'.right)
      · simp [hp,x,y,(bits _ _ _).1,(bits _ _ _).2.1]
    have eq := hf.agree (by simp [he,bit,x,y,(bits _ _ _).1,(bits _ _ _).2.2]) e
    simp [lowWeight,x,y,triple_count hs] at eq
  · -- Adding the repeated input back to the first parity just recovers j.
    apply hm.rest.fresh
    exact ⟨bit j,.inl (bit_mem (by simp)),fun t => (t ^^ p) ^^ r,fun x => by
      rw [he,hp,bit,bit,← Bool.xor_assoc _ _ p,xor_cancel_left]⟩

/-- Exactly one and at most one both need four gates on three inputs. -/
theorem four_gates (hs : s.Nodup) (hl : s.length = 3)
    (hc : Computes (inputs s) C (lowWeight s h)) : 4 ≤ C.length := by
  obtain ⟨D,hm,hn⟩ := hc.cost.minimum
  by_cases hh : D.length ≤ 3
  · obtain ⟨i,j,k,g,a,b,hp,rfl,ht,ha,hr⟩ := (lowWeight_rows hs h).shape hs hl hm hh
    rw [inputs_perm hp,lowWeight_perm hp] at hm
    exact False.elim (three_impossible (hp.nodup_iff.mp hs) hm ht ha hr)
  omega

end Mod4B2
