import Mod4B2.Single

set_option autoImplicit false

namespace Mod4B2

/-!
# Live signals at a cut

A program enters its next gate with a list of distinct signals.
Each signal has a reader in the remaining program unless the program
has ended. A gate spends its two operands and may keep either or both.
-/

def scope (L : List Signal) : Pool := fun w => w = zero ∨ w ∈ L

def Used (C : Program) (u : Signal) := ∃ a ∈ C, a.Reads u

structure Live (f : Signal) (C : Program) (L : List Signal) : Prop where
  best : Minimum (scope L) f C
  unique : L.Nodup
  last : C = [] → L.length ≤ 1
  needed : C ≠ [] → ∀ w ∈ L, Used C w

def Takes (g : Gate) (x y : Signal) : Prop :=
  (g.left = x ∧ g.right = y) ∨ (g.left = y ∧ g.right = x)

def Retains (x y : Signal) (R L : List Signal) : Prop :=
  L = R ∨ L = x::R ∨ L = y::R ∨ L = x::y::R

variable {f : Signal} {L R K : List Signal} {g : Gate} {x y : Signal} {C : Program}

theorem Live.perm (h : Live f C L) (hp : L.Perm K) : Live f C K := by
  have he : scope L = scope K := by
    funext w
    simp only [scope,hp.mem_iff]
  exact ⟨he ▸ h.best,h.unique.perm hp,fun e => hp.length_eq ▸ h.last e,
    fun hne w hw => h.needed hne w (hp.mem_iff.mpr hw)⟩

theorem Live.operands (h : Live f (g::C) L) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ g.left = x ∧ g.right = y := by
  have aux : ∀ w, g.Reads w → ∃ x ∈ L, w = x := by
    intro w hr
    rcases h.best.legal.1.mem hr with e | hw
    · exact False.elim (h.best.not_fixed_arg hr ⟨false,fun a => by rw [e]; rfl⟩)
    exact ⟨w,hw,rfl⟩
  obtain ⟨x,hx,he⟩ := aux _ (.inl rfl)
  obtain ⟨y,hy,he'⟩ := aux _ (.inr rfl)
  exact ⟨x,hx,y,hy,fun e => h.best.distinct (by rw [he,he',e]),he,he'⟩

theorem Retains.sub (h : Retains x y R L) : L.Sublist (x::y::R) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact .cons _ (.cons _ (.refl _))
  · exact .cons_cons _ (.cons _ (.refl _))
  · exact .cons _ (.refl _)
  · exact .refl _

theorem Live.retain (h : Live f (g::C) (x::y::R)) (ht : Takes g x y) :
    ∃ L, Retains x y R L ∧ ∀ w, w ∈ L ↔
      w ∈ (x::y::R) ∧ Used C w := by
  have hu : ∀ w ∈ R, Used C w := by
    intro w hw
    obtain ⟨a,ha,hr⟩ := h.needed (by simp) w (by simp [hw])
    rcases List.mem_cons.mp ha with rfl | ha
    · have hn := h.unique
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      rcases ht with ⟨e,e'⟩|⟨e,e'⟩ <;> rcases hr with rfl|rfl <;>
        simp only [e,e'] at hw
      · exact False.elim (hn.1.2 hw)
      · exact False.elim (hn.2.1 hw)
      · exact False.elim (hn.2.1 hw)
      · exact False.elim (hn.1.2 hw)
    · exact ⟨a,ha,hr⟩
  have he : ∀ w, w ∈ (x::y::R) ∧ Used C w ↔
      (w = x ∧ Used C x) ∨ (w = y ∧ Used C y) ∨ w ∈ R := by
    intro w
    simp only [List.mem_cons]
    constructor
    · rintro ⟨(rfl|rfl|hm),hw⟩
      · exact .inl ⟨rfl,hw⟩
      · exact .inr (.inl ⟨rfl,hw⟩)
      · exact .inr (.inr hm)
    · rintro (⟨rfl,hx⟩|⟨rfl,hy⟩|hw)
      · exact ⟨.inl rfl,hx⟩
      · exact ⟨.inr (.inl rfl),hy⟩
      · exact ⟨.inr (.inr hw),hu w hw⟩
  by_cases hx : Used C x <;> by_cases hy : Used C y
  · exact ⟨x::y::R,.inr (.inr (.inr rfl)),by intro w; rw [he]; simp [hx,hy]⟩
  · exact ⟨x::R,.inr (.inl rfl),by intro w; rw [he]; simp [hx,hy]⟩
  · exact ⟨y::R,.inr (.inr (.inl rfl)),by intro w; rw [he]; simp [hx,hy]⟩
  · exact ⟨R,.inl rfl,by intro w; rw [he]; simp [hx,hy]⟩

theorem Live.next (h : Live f (g::C) (x::y::R)) (ht : Takes g x y) :
    ∃ L, Retains x y R L ∧ Live f C (g.out::L) ∧
      ∀ w, w ∈ L ↔ w ∈ x::y::R ∧ Used C w := by
  obtain ⟨L,hk,hm⟩ := h.retain ht
  have sub : ∀ w, scope (g.out::L) w → put (scope (x::y::R)) g.out w := by
    intro w hw
    simp only [scope,List.mem_cons] at hw
    rcases hw with e|e|hw
    · exact .inl (.inl e)
    · exact .inr e
    · exact .inl (.inr ((hm w).mp hw).1)
  have old : ∀ w, put (scope (x::y::R)) g.out w → Used C w → scope (g.out::L) w := by
    rintro w ((h0|hw)|e) hu
    · exact .inl h0
    · exact .inr (List.mem_cons_of_mem _ ((hm w).mpr ⟨hw,hu⟩))
    · exact .inr (List.mem_cons.mpr (.inl e))
  have hb : Minimum (scope (g.out::L)) f C := by
    refine ⟨⟨h.best.rest.legal.replace (fun a ha w hr hw => old w hw ⟨a,ha,hr⟩),?_⟩,
      fun D hD => h.best.rest.optimal D (hD.mono sub)⟩
    obtain ⟨w,(hw|e)|hw,hq⟩ := h.best.rest.result
    · exact False.elim (h.best.not_unary hw hq)
    · exact ⟨w,.inl (.inr (List.mem_cons.mpr (.inl e))),hq⟩
    · exact ⟨w,.inr hw,hq⟩
  refine ⟨L,hk,⟨hb,?_,?_,?_⟩,hm⟩
  · rw [List.nodup_cons]
    refine ⟨?_,h.unique.sublist hk.sub⟩
    intro hw
    exact h.best.fresh (Free.of_mem (.inr ((hm _).mp hw).1))
  · intro e
    subst C
    cases L with
    | nil => simp
    | cons a L =>
      obtain ⟨b,hb,_⟩ := ((hm a).mp List.mem_cons_self).2
      contradiction
  · intro hne w hw
    rcases List.mem_cons.mp hw with e | hw
    · rw [e]
      cases C with
      | nil => contradiction
      | cons a C => exact h.best.active (h.best.rest.not_unary (.inr rfl))
    exact ((hm w).mp hw).2

theorem Live.first (h : Live f (g::C) L) :
    ∃ x y R, L.Perm (x::y::R) ∧ Takes g x y := by
  classical
  obtain ⟨x,hx,y,hy,hn,he,he'⟩ := h.operands
  have hm := (List.mem_erase_of_ne hn.symm).mpr hy
  exact ⟨x,y,_,(List.perm_cons_erase hx).trans ((List.perm_cons_erase hm).cons x),
    .inl ⟨he,he'⟩⟩

/-- At most one more live signal than the number of remaining gates. -/
theorem Live.width (h : Live f C L) : L.length ≤ C.length + 1 := by
  induction C generalizing L with
  | nil => exact h.last rfl
  | cons g C ih =>
    obtain ⟨x,y,R,hp,ht⟩ := h.first
    obtain ⟨K,hk,h',_⟩ := (h.perm hp).next ht
    have hl := ih h'
    rw [hp.length_eq]
    rcases hk with rfl | rfl | rfl | rfl <;> simp only [List.length_cons] at * <;> omega

theorem Live.first_gap (h : Live f (g::C) (x::y::R)) (ht : Takes g x y)
    (hl : (g::C).length ≤ (x::y::R).length) : Avoids C x ∨ Avoids C y := by
  obtain ⟨K,hk,h',hm⟩ := h.next ht
  have hw := h'.width
  have hn := h.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have aux : ∀ w, w ∈ x::y::R → w ∉ K → Avoids C w :=
    fun w hw' hno a ha hr => hno ((hm w).mpr ⟨hw',a,ha,hr⟩)
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inl (aux _ List.mem_cons_self hn.1.2)
  · exact .inr (aux _ (by simp) (by simp [Ne.symm hn.1.1,hn.2.1]))
  · exact .inl (aux _ List.mem_cons_self (by simp [hn.1.1,hn.1.2]))
  · simp only [List.length_cons] at hw hl
    omega

theorem scope_bits (s : List Nat) : scope (s.map bit) = inputs s := by
  funext w
  simp [scope,inputs,eq_comm]

theorem live_bits {s : List Nat} (h : Minimum (inputs s) f (g::C)) (hs : s.Nodup)
    (hu : ∀ i ∈ s, Used (g::C) (bit i)) : Live f (g::C) (s.map bit) := by
  refine ⟨by rw [scope_bits]; exact h,List.pairwise_map.mpr ?_,by simp,?_⟩
  · exact List.Pairwise.imp (fun hn e => hn (bit_inj e)) hs
  intro _ w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact hu i hi

theorem Live.orient {s : List Nat} (h : Live f (g::C) (s.map bit))
    (hl : (g::C).length ≤ s.length) :
    ∃ i j d, s.Perm (i::j::d) ∧ Takes g (bit i) (bit j) ∧ Avoids C (bit j) := by
  have h' := h.best
  rw [scope_bits] at h'
  obtain ⟨i,hi,j,hj,hn,hi',hj'⟩ := h'.head_bits
  obtain ⟨d,hp⟩ := split_pair hi hj hn
  have ht := h.perm (hp.map bit)
  have he := hp.length_eq
  simp only [List.map_cons] at ht
  rcases ht.first_gap (.inl ⟨hi',hj'⟩) (by simp only [List.length_cons,List.length_map] at hl he ⊢; omega) with h1|h2
  · exact ⟨j,i,d,hp.trans (.swap _ _ _),.inr ⟨hi',hj'⟩,h1⟩
  · exact ⟨i,j,d,hp,.inl ⟨hi',hj'⟩,h2⟩

end Mod4B2
