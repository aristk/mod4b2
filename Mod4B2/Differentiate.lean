import Mod4B2.Derivative

set_option autoImplicit false

namespace Mod4B2

/-!
# Compiling the derivative circuit

The source pool is split into a wire on the private path and side
signals independent of the selected input. Gates outside the path
are copied. At each path gate we charge the saving from Track.gate.
-/

theorem put_commute (S : Pool) (u v : Signal) :
    put (put S u) v = put (put S v) u := by
  funext x
  simp only [put,or_assoc]
  rw [or_comm (a := x = u) (b := x = v)]

variable {S T : Pool} {u v f : Signal} {g : Gate} {C : Program} {i a k : Nat}

theorem Minimum.before_path (h : Minimum (put S u) f (g::C)) (hn : ¬ g.Reads u) :
    g.Ready S ∧ Minimum (put (put S g.out) u) f C := by
  have hr := h.rest
  rw [put_commute] at hr
  exact ⟨⟨h.legal.1.1.resolve_right (fun e => hn (.inl e)),
    h.legal.1.2.resolve_right (fun e => hn (.inr e))⟩,hr⟩

theorem Minimum.along_path (h : Minimum (put S u) f (g::C)) (hr : g.Reads u)
    (ha : Avoids C u) :
    (∃ v, S v ∧ Binary u v g.out) ∧ Minimum (put S g.out) f C := by
  obtain ⟨v,hv,he,_⟩ := hr.other_input
  have hn : v ≠ u := by
    intro e
    subst v
    obtain ⟨o,ho⟩ := he
    exact h.fresh ⟨u,.inr rfl,fun x => o x x,ho⟩
  have ht := h.rest
  rw [put_commute] at ht
  exact ⟨⟨v,(h.legal.1.mem hv).resolve_right hn,he⟩,
    ht.toComputes.drop ha (h.not_unary (.inr rfl)),
    fun D hD => ht.optimal D (hD.mono (fun _ hw => .inl hw))⟩

theorem Blind.unary (h : Blind i u) (hf : Unary u f) : Blind i f := by
  obtain ⟨p,hp⟩ := hf
  exact fun x y he => (hp x).trans ((congrArg p (h x y he)).trans (hp y).symm)

theorem Private.compile (h : Private u C) (hm : Minimum (put S u) f C)
    (hne : ¬ Blind i f) (hs : ∀ v, S v → Blind i v)
    (he : Sim (setBit i false) S T) (ht : Track T i u a k) :
    ∃ D j l, Legal T D ∧ Track (reach T D) i f j l ∧
      D.length+j+l ≤ C.length+a+k := by
  induction C generalizing S T u a k with
  | nil =>
    obtain ⟨w,hw,hq⟩ := hm.result
    rw [reach_nil] at hw
    rcases hw with hw|rfl
    · exact False.elim (hne ((hs w hw).unary hq))
    have hn : ¬ Fixed f := fun ⟨_,hb⟩ => hne fun x y _ => (hb x).trans (hb y).symm
    exact ⟨[],a,k,trivial,by rw [reach_nil]; exact ht.output hq hn,Nat.le_refl _⟩
  | cons g C ih =>
    rw [Private] at h
    obtain ⟨ha,hp⟩ := h
    by_cases hr : g.Reads u
    · rw [nextWire,if_pos hr] at hp
      obtain ⟨⟨v,hv,hg⟩,hm'⟩ := hm.along_path hr (ha hr)
      obtain ⟨D,j,l,hD,ht',hn⟩ := ht.gate hg (hs v hv) (he v hv)
      obtain ⟨E,p,q,hE,ht'',hn'⟩ := ih hp hm' hs (he.mono (fun _ hw => .inl hw)) ht'
      exact ⟨D++E,p,q,legal_append.mpr ⟨hD,hE⟩,by rw [reach_append]; exact ht'',by
        rw [List.length_append,List.length_cons]; omega⟩
    · rw [nextWire,if_neg hr] at hp
      obtain ⟨hg,hm'⟩ := hm.before_path hr
      have hs' : ∀ v, put S g.out v → Blind i v := by
        rintro v (hv|rfl)
        · exact hs v hv
        exact (hs _ hg.1).binary (hs _ hg.2) ⟨g.op,fun _ => rfl⟩
      obtain ⟨b,hb,hb'⟩ := he.gate hg
      have he' : Sim (setBit i false) (put S g.out) (put T b.out) :=
        (he.mono (fun _ hw => .inl hw)).put (Free.of_mem (.inr hb'.symm))
      obtain ⟨D,j,l,hD,ht',hn⟩ := ih hp hm' hs' he' (ht.mono (fun _ hw => .inl hw))
      exact ⟨b::D,j,l,⟨hb,hD⟩,by rw [reach_cons]; exact ht',by
        simp only [List.length_cons]; omega⟩

theorem inputs_cons (i : Nat) (s : List Nat) : inputs (i::s) = put (inputs s) (bit i) := by
  funext w
  simp [put,inputs,or_comm,or_left_comm]

theorem Private.input {s d : List Nat} (h : Private (bit i) C)
    (hm : Minimum (inputs s) f C) (hp : s.Perm (i::d)) (hs : s.Nodup) (hne : ¬ Blind i f) :
    ∃ D a k, Legal (inputs d) D ∧ Track (reach (inputs d) D) i f a k ∧
      D.length+a+k ≤ C.length := by
  rw [inputs_perm hp,inputs_cons] at hm
  have hn := (List.nodup_cons.mp (hp.nodup_iff.mp hs)).1
  have hb : ∀ v, inputs d v → Blind i v := by
    rintro v (rfl|⟨j,hj,rfl⟩)
    · exact fun _ _ _ => rfl
    exact fun _ _ hxy => hxy j (fun e => hn (e ▸ hj))
  have he : Sim (setBit i false) (inputs d) (inputs d) :=
    fun v hv => ⟨v,hv,id,fun x => hb v hv _ x (fun j hj => setBit_ne hj _ _)⟩
  exact h.compile hm hne hb he (Track.start _ _ (.inl rfl))

end Mod4B2
