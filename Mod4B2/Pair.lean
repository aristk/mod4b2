import Mod4B2.Delay

set_option autoImplicit false

namespace Mod4B2

/-!
# The first repeated occurrence

Write the program as Q, P, T, R. The first gate Q takes two primary
inputs. The list P uses neither of them directly. The gate T reads
the first one. We choose the order of the two names accordingly.
-/

theorem find_first {α : Type} {L : List α} {p : α → Prop} (h : ∃ a ∈ L, p a) :
    ∃ A b B, L = A ++ b::B ∧ p b ∧ ∀ x ∈ A, ¬ p x := by
  induction L with
  | nil => simp at h
  | cons g L ih =>
    by_cases h0 : p g
    · exact ⟨[],g,L,rfl,h0,by simp⟩
    obtain ⟨a,ha,hp⟩ := h
    obtain ⟨A,b,B,he,hb,hA⟩ := ih ⟨a,(List.mem_cons.mp ha).resolve_left (fun e => h0 (e ▸ hp)),hp⟩
    exact ⟨g::A,b,B,by rw [he]; rfl,hb,by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h0
      · exact hA _ hx⟩

abbrev layout (q : Gate) (P : Program) (t : Gate) (R : Program) : Program :=
  q :: (P ++ t::R)

abbrev before (s : List Nat) (q : Gate) (P : Program) :=
  reach (put (inputs s) q.out) P

structure PairCase (s : List Nat) (r i j : Nat) (q : Gate) (P : Program)
    (t : Gate) (R : Program) : Prop where
  best : Minimum (inputs s) (test s r) (layout q P t R)
  quiet : Quiet s (layout q P t R)
  names : s.Nodup
  large : 5 ≤ s.length
  first : i ∈ s
  second : j ∈ s
  ne : i ≠ j
  qi : q.Reads (bit i)
  qj : q.Reads (bit j)
  parQ : q.Parity
  noi : Avoids P (bit i)
  noj : Avoids P (bit j)
  ti : t.Reads (bit i)
  parT : t.Parity
  late : Late (bit i) (bit j) (before s q P) (test s r) (t::R)

variable {s : List Nat} {r i j : Nat} {q t : Gate} {P R C : Program}

theorem minimum_late (h : Minimum (inputs s) (test s r) (q::C)) (i j : Nat) :
    ∃ D, Minimum (inputs s) (test s r) (q::D) ∧ D.length = C.length ∧
      Late (bit i) (bit j) (put (inputs s) q.out) (test s r) D := by
  let p := fun D : Program => Computes (put (inputs s) q.out) D (test s r) ∧ D.length = C.length
  obtain ⟨D,⟨hc,he⟩,hl⟩ := minimize p (distance (bit i) (bit j))
    (a := C) ⟨h.rest.toComputes,rfl⟩
  refine ⟨D,⟨computes_cons.mpr ⟨h.legal.1,hc⟩,fun E g => ?_⟩,he,?_⟩
  · simpa only [List.length_cons,he] using h.optimal E g
  · exact fun E hE he' => hl E ⟨hE,he'.trans he⟩

theorem form_pair (h : Minimum (inputs s) (test s r) (layout q P t R))
    (hs : s.Nodup) (hl : 5 ≤ s.length) (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j)
    (hq : q.Reads (bit i)) (hq' : q.Reads (bit j))
    (hquiet : Quiet s (layout q P t R)) (ht : t.Reads (bit i))
    (ha : Avoids P (bit i)) (hb : Avoids P (bit j))
    (hd : Late (bit i) (bit j) (put (inputs s) q.out) (test s r) (P ++ t::R)) :
    PairCase s r i j q P t R := by
  have hm : t ∈ P ++ t::R := List.mem_append_right _ List.mem_cons_self
  have hqt : q ≠ t := fun e => (List.nodup_cons.mp h.nodup).1 (e ▸ hm)
  have he : t ∈ layout q P t R := List.mem_cons_of_mem _ hm
  have hq0 : q ∈ layout q P t R := List.mem_cons_self
  have hp := hquiet.parity h hs (by omega) hi hq0 he hqt hq ht
  have hp' := hquiet.parity h hs (by omega) hi he hq0 hqt.symm ht hq
  exact ⟨h,hquiet,hs,hl,hi,hj,hn,hq,hq',hp,ha,hb,ht,hp',hd.tail (legal_append.mp h.legal.2).1⟩

theorem choose_pair (h : Minimum (inputs s) (test s r) (q::C)) (hs : s.Nodup)
    (hl : 5 ≤ s.length) (hquiet : ∀ D, Minimum (inputs s) (test s r) D → Quiet s D) :
    ∃ i j P t R, PairCase s r i j q P t R ∧ (layout q P t R).length = (q::C).length := by
  obtain ⟨i,hi,j,hj,hn,hx,hy⟩ := h.head_bits
  obtain ⟨D,hd,he,hLate⟩ := minimum_late h i j
  obtain ⟨P,t,R,rfl,ht,hA⟩ := find_first (hd.repeated hs (by omega) hi hj hn hx hy)
  have ha : Avoids P (bit i) := fun a hm hr => hA a hm (.inl hr)
  have hb : Avoids P (bit j) := fun a hm hr => hA a hm (.inr hr)
  have hq := hquiet _ hd
  rcases ht with ht|ht
  · exact ⟨i,j,P,t,R,form_pair hd hs hl hi hj hn (.inl hx) (.inr hy) hq ht ha hb hLate,
      congrArg Nat.succ he⟩
  · exact ⟨j,i,P,t,R,form_pair hd hs hl hj hi hn.symm (.inr hy) (.inl hx) hq ht hb ha hLate.swap,
      congrArg Nat.succ he⟩

namespace PairCase

variable (h : PairCase s r i j q P t R)
include h

theorem bits_ne : bit i ≠ bit j := fun e => h.ne (bit_inj e)

theorem at_t : Minimum (before s q P) (test s r) (t::R) := h.best.rest.tail

theorem prefix_legal : Legal (put (inputs s) q.out) P :=
  (legal_append.mp h.best.legal.2).1

theorem eval_q : ∃ p, ∀ x, q.out x = ((x i ^^ x j) ^^ p) := by
  obtain ⟨w,p,_,he,hcases⟩ := h.parQ.other_given h.qi
  have hw := (hcases _ h.qj).resolve_left h.bits_ne.symm
  subst w
  exact ⟨p,he⟩

theorem free_pair : Free (before s q P) (fun x => bit i x ^^ bit j x) := by
  obtain ⟨p,hp⟩ := h.eval_q
  exact ⟨q.out,.inl (.inr rfl),fun b => b ^^ p,fun x => by
    simp only [hp,bit,xor_cancel]⟩

theorem side : ∃ w p, before s q P w ∧ w ≠ bit i ∧ w ≠ bit j ∧ w ≠ q.out ∧
    ∀ x, t.out x = ((x i ^^ w x) ^^ p) := by
  obtain ⟨w,p,hw,he,_⟩ := h.parT.other_given h.ti
  have hv := h.at_t.legal.1.mem hw
  have hi : before s q P (bit i) := .inl (.inl (bit_mem h.first))
  obtain ⟨h1,h2⟩ := side_fresh h.at_t hi h.free_pair he
  refine ⟨w,p,hv,h1,h2,?_,he⟩
  intro e
  subst w
  obtain ⟨d,hd⟩ := h.eval_q
  apply h.at_t.fresh
  refine ⟨bit j,.inl (.inl (bit_mem h.second)),fun z => ((z ^^ d) ^^ p),?_⟩
  intro x
  rw [he,hd]
  simp only [bit]
  cases x i <;> cases x j <;> cases d <;> cases p <;> rfl

theorem no_q : ¬ t.Reads q.out := by
  intro hr
  obtain ⟨w,p,_,he,hcases⟩ := h.parT.other_given h.ti
  rcases hcases _ hr with e | e
  · exact h.best.fresh (Free.of_mem (e.symm ▸ bit_mem h.first))
  obtain ⟨a,ha⟩ := h.eval_q
  subst w
  apply h.at_t.fresh
  refine ⟨bit j,.inl (.inl (bit_mem h.second)),fun z => ((z ^^ a) ^^ p),?_⟩
  intro x
  rw [he,ha]
  simp only [bit]
  cases x i <;> cases x j <;> cases a <;> cases p <;> rfl

end PairCase
end Mod4B2
