import Mod4B2.Faces

set_option autoImplicit false

namespace Mod4B2

/-!
# A private path in a circuit of size at most 2n − 2

Follow each original input until its signal is used more than once.
Each repeated use loses at most one label. Two surviving labels cannot
meet, by the XOR and NOR faces. This leaves a private path from some
input to the output.
-/

open Classical

noncomputable def nextWire (g : Gate) (u : Signal) := if g.Reads u then g.out else u

def Private (u : Signal) : Program → Prop
  | [] => True
  | g::C => (g.Reads u → Avoids C u) ∧ Private (nextWire g u) C

structure Labels (s : List Nat) (L : List Signal) (I : List Nat) (m : Nat → Signal) : Prop where
  names : I.Nodup
  inside : I ⊆ s
  marked : ∀ i ∈ I, m i ∈ L
  unique : ∀ i ∈ I, ∀ j ∈ I, m i = m j → i = j
  alone : ∀ i ∈ I, ∀ w ∈ L, w ≠ m i → Blind i w

variable {i j : Nat} {s I J : List Nat} {L R K : List Signal}
variable {m : Nat → Signal} {x y w : Signal} {g : Gate} {C : Program}

theorem Labels.start (hs : s.Nodup) : Labels s (s.map bit) s bit := by
  refine ⟨hs,fun _ h => h,fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩,
    fun _ _ _ _ he => bit_inj he,?_⟩
  intro i _ w hw hn
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
  exact fun _ _ hxy => hxy k fun e => hn (congrArg bit e)

theorem Labels.perm (h : Labels s L I m) (hp : L.Perm K) : Labels s K I m :=
  ⟨h.names,h.inside,fun i hi => hp.mem_iff.mp (h.marked i hi),h.unique,
    fun i hi w hw => h.alone i hi w (hp.mem_iff.mpr hw)⟩

theorem Labels.restrict (h : Labels s L I m) (hj : J.Sublist I) : Labels s L J m :=
  ⟨h.names.sublist hj,fun _ hi => h.inside (hj.subset hi),
    fun i hi => h.marked i (hj.subset hi),
    fun i hi j hj' => h.unique i (hj.subset hi) j (hj.subset hj'),
    fun i hi => h.alone i (hj.subset hi)⟩

theorem Labels.drop (h : Labels s L I m) (u : Signal) :
    ∃ J : List Nat, J.Sublist I ∧ I.length ≤ J.length + 1 ∧ ∀ i ∈ J, m i ≠ u := by
  by_cases hu : ∃ i ∈ I, m i = u
  · obtain ⟨i,hi,he⟩ := hu
    refine ⟨I.erase i,List.erase_sublist,by rw [List.length_erase_of_mem hi]; omega,?_⟩
    intro j hj hq
    have e := h.unique j (List.mem_of_mem_erase hj) i hi (hq.trans he.symm)
    exact h.names.not_mem_erase (e ▸ hj)
  · exact ⟨I,.refl _,by omega,fun i hi e => hu ⟨i,hi,e⟩⟩

theorem Takes.cases (ht : Takes g x y) (hw : g.Reads w) : w = x ∨ w = y := by
  rcases ht with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hw with e|e
  · exact .inl (e.symm.trans h1)
  · exact .inr (e.symm.trans h2)
  · exact .inr (e.symm.trans h1)
  · exact .inl (e.symm.trans h2)

theorem Takes.two (h1 : g.Reads x) (h2 : g.Reads y) (hne : x ≠ y) : Takes g x y := by
  rcases h1 with e|e <;> rcases h2 with f|f
  · exact False.elim (hne (e.symm.trans f))
  · exact .inl ⟨e,f⟩
  · exact .inr ⟨f,e⟩
  · exact False.elim (hne (e.symm.trans f))

theorem Labels.charge (h : Labels s (x::y::R) I m)
    (ht : Takes g x y) (hn : (x::y::R).Nodup) (hk : Retains x y R K) :
    ∃ J : List Nat, J.Sublist I ∧ I.length + R.length ≤ J.length + K.length ∧
      ∀ i ∈ J, g.Reads (m i) → m i ∉ K := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have hr : ∀ i, g.Reads (m i) → m i ∉ R := by
    intro i hi
    rcases ht.cases hi with e|e
    · exact e.symm ▸ hn.1.2
    · exact e.symm ▸ hn.2.1
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨I,.refl _,Nat.le_refl _,fun i _ => hr i⟩
  · obtain ⟨J,hj,he,hx⟩ := h.drop x
    exact ⟨J,hj,by simp only [List.length_cons]; omega,fun i hi hg =>
      fun hw => hr _ hg ((List.mem_cons.mp hw).resolve_left (hx i hi))⟩
  · obtain ⟨J,hj,he,hy⟩ := h.drop y
    exact ⟨J,hj,by simp only [List.length_cons]; omega,fun i hi hg =>
      fun hw => hr _ hg ((List.mem_cons.mp hw).resolve_left (hy i hi))⟩
  · obtain ⟨J,hj,he,hx⟩ := h.drop x
    obtain ⟨B,hb,hb',hy⟩ := (h.restrict hj).drop y
    exact ⟨B,hb.trans hj,by simp only [List.length_cons]; omega,
      fun i hi hg => False.elim
        (((ht.cases hg).resolve_left (hx i (hb.subset hi))) |> hy i hi)⟩

theorem Labels.advance (h : Labels s (x::y::R) I m)
    (hs : s.Nodup) (hl : 3 ≤ s.length) (ht : Takes g x y)
    (hk : Retains x y R K) (hn : Live (test s 1) C (g.out::K))
    (hdrop : ∀ i ∈ I, g.Reads (m i) → m i ∉ K) :
    Labels s (g.out::K) I (fun i => nextWire g (m i)) := by
  have kept : ∀ i ∈ I, ¬ g.Reads (m i) → m i ∈ K := by
    intro i hi hu
    have hr : m i ∈ R := by
      rcases List.mem_cons.mp (h.marked i hi) with he|hm
      · rcases ht with ⟨e,_⟩|⟨_,e⟩
        · exact False.elim (hu (.inl (e.trans he.symm)))
        · exact False.elim (hu (.inr (e.trans he.symm)))
      rcases List.mem_cons.mp hm with he|hm
      · rcases ht with ⟨_,e⟩|⟨e,_⟩
        · exact False.elim (hu (.inr (e.trans he.symm)))
        · exact False.elim (hu (.inl (e.trans he.symm)))
      exact hm
    rcases hk with rfl|rfl|rfl|rfl <;> simp [hr]
  have off : ∀ i ∈ I, g.Reads (m i) → ∀ w ∈ K, Blind i w := by
    intro i hi hg w hw
    exact h.alone _ hi _ (hk.sub.subset hw) (fun e => hdrop i hi hg (e ▸ hw))
  have read : ∀ v, g.Reads v → v ∈ x::y::R := by
    intro v hv
    rcases ht.cases hv with rfl|rfl <;> simp
  have hnew := (List.nodup_cons.mp hn.unique).1
  refine ⟨h.names,h.inside,?_,?_,?_⟩
  · intro i hi
    by_cases e : g.Reads (m i)
    · simp [nextWire,e]
    · simp [nextWire,e,kept i hi e]
  · intro i hi j hj he
    by_cases hx : g.Reads (m i) <;> by_cases hy : g.Reads (m j) <;>
      simp only [nextWire,hx,hy,↓reduceIte] at he
    · by_cases e : m i = m j
      · exact h.unique i hi j hj e
      have hne : i ≠ j := fun e' => e (congrArg m e')
      exact False.elim (no_meeting hs hl (h.inside hi) (h.inside hj) hne
        (Takes.two hx hy e) (h.alone _ hj _ (h.marked _ hi) e)
        (h.alone _ hi _ (h.marked _ hj) (Ne.symm e))
        (fun w hw => ⟨off _ hi hx w hw,off _ hj hy w hw⟩) hn.best.toComputes)
    · exact False.elim (hnew (he.symm ▸ kept j hj hy))
    · exact False.elim (hnew (he ▸ kept i hi hx))
    · exact h.unique i hi j hj he
  · intro i hi w hw he
    by_cases hx : g.Reads (m i)
    · simp only [nextWire,hx,↓reduceIte] at he
      exact off i hi hx w ((List.mem_cons.mp hw).resolve_left he)
    · simp only [nextWire,hx,↓reduceIte] at he
      rcases List.mem_cons.mp hw with rfl|hw
      · have hb : ∀ a, g.Reads a → Blind i a :=
          fun a ha => h.alone i hi a (read _ ha) (fun e => hx (e ▸ ha))
        exact (hb g.left (.inl rfl)).binary (hb g.right (.inr rfl))
          ⟨g.op,fun _ => rfl⟩
      · exact h.alone i hi _ (hk.sub.subset hw) he

theorem Labels.survivor (h : Labels s L I m) (hs : s.Nodup) (hl : 3 ≤ s.length)
    (hc : Live (test s 1) C L) (hn : C.length + 1 < I.length + L.length) :
    ∃ i ∈ I, Private (m i) C := by
  induction C generalizing L I m with
  | nil =>
    have := hc.last rfl
    cases I with
    | nil => simp at hn; omega
    | cons i I => exact ⟨i,List.mem_cons_self,trivial⟩
  | cons g C ih =>
    obtain ⟨x,y,R,hp,ht⟩ := hc.first
    have hb := hc.perm hp
    obtain ⟨K,hk,hc',hm⟩ := hb.next ht
    obtain ⟨J,hj,he,hdrop⟩ := (h.perm hp).charge ht hb.unique hk
    have h' := ((h.perm hp).restrict hj).advance hs hl ht hk hc' hdrop
    have ht' : C.length + 1 < J.length + (g.out::K).length := by
      rw [hp.length_eq] at hn
      simp only [List.length_cons] at hn ⊢
      omega
    obtain ⟨i,hi,hu⟩ := ih h' hc' ht'
    have hi' := hj.subset hi
    refine ⟨i,hi',?_,hu⟩
    intro hr a ha ha'
    exact hdrop i hi hr ((hm _).mpr ⟨(h.perm hp).marked i hi',a,ha,ha'⟩)

theorem private_path (hs : s.Nodup) (hl : 3 ≤ s.length)
    (h : Minimum (inputs s) (test s 1) C) (hn : C.length + 2 ≤ 2*s.length) :
    ∃ i ∈ s, Private (bit i) C := by
  cases C with
  | nil => exact False.elim ((test_vital hs (by omega)).not_free hs (by omega)
      (by simpa using h.result))
  | cons g C =>
    exact (Labels.start hs).survivor hs hl (test_live h hs (by omega))
      (by rw [List.length_map]; omega)

end Mod4B2
