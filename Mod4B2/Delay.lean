import Mod4B2.Single

set_option autoImplicit false

namespace Mod4B2

/-!
# Moving a private XOR past its other predecessors

Among minimum programs with a given first gate, minimize the sum of
distances to the end of the program over the remaining uses of its
two inputs. Thus the first such use cannot feed a private XOR chain.
The proof carries out one reassociation, preserving the computed
signal by equality on all assignments.
-/

open Classical

def Mark (x y : Signal) (g : Gate) : Prop := g.Reads x ∨ g.Reads y

noncomputable def distance (x y : Signal) : Program → Nat
  | [] => 0
  | g::C => (if Mark x y g then C.length else 0) + distance x y C

def Late (x y : Signal) (S : Pool) (f : Signal) (C : Program) : Prop :=
  ∀ D, Computes S D f → D.length = C.length → distance x y C ≤ distance x y D

variable {x y w v u f : Signal} {S : Pool} {A B C D : Program} {g a b : Gate}

theorem Late.swap (h : Late x y S f C) : Late y x S f C := by
  have he (L : Program) : distance x y L = distance y x L := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      have hm : Mark x y g = Mark y x g := propext or_comm
      rw [distance,distance,hm,ih]
  intro E hc hl
  rw [← he, ← he]
  exact h E hc hl

theorem Late.rest (h : Late x y S f (g::C)) (hg : g.Ready S) :
    Late x y (put S g.out) f C := by
  intro E he hl
  have le := h _ (computes_cons.mpr ⟨hg,he⟩) (by simp [hl])
  rw [distance,distance,hl] at le
  exact Nat.le_of_add_le_add_left le

theorem Late.tail (h : Late x y S f (A ++ C)) (hl : Legal S A) :
    Late x y (reach S A) f C := by
  induction A generalizing S with
  | nil => simpa using h
  | cons g A ih =>
    rw [List.cons_append] at h
    rw [reach_cons]
    exact ih (h.rest hl.1) hl.2

private theorem distance_extra (x y : Signal) (A B D : Program) (hl : D.length = B.length + 1) :
    distance x y (A ++ D) + distance x y B ≤
      distance x y (A ++ B) + distance x y D + A.length := by
  induction A with
  | nil => simp [Nat.add_comm]
  | cons a A ih =>
    simp only [List.cons_append,distance,List.length_append,List.length_cons,hl]
    by_cases h : Mark x y a <;> simp only [h, if_true, if_false] <;> omega

theorem earlier (hg : Mark x y g) (ha : ¬ Mark x y a) (hn : ¬ Mark x y b) (A B) (k : Gate) :
    distance x y (A ++ a::k::B) < distance x y (g::(A ++ b::B)) := by
  have h := distance_extra x y A (b::B) (a::k::B) rfl
  rw [distance,hg |> if_pos]
  simp only [distance,ha,hn,if_false,List.length_cons,List.length_append] at h ⊢
  by_cases hk : Mark x y k <;> simp only [hk,if_true,if_false] at h <;> omega

theorem private_use (h : Computes S (g::(A ++ b::B)) f)
    (ha : Avoids A g.out) (hb : Avoids B g.out) (ho : ¬ Unary g.out f)
    (hd : Legal (reach S A) D) (hw : reach (reach S A) D b.out) :
    Computes S (A ++ (D ++ B)) f := by
  obtain ⟨_,hc⟩ := computes_cons.mp h
  obtain ⟨hl,hh⟩ := computes_append.mp hc
  obtain ⟨_,hr⟩ := computes_cons.mp hh
  have he : put (reach (put S g.out) A) b.out = put (put (reach S A) b.out) g.out := by
    funext w
    simp only [put,reach]
    exact propext (by constructor <;> rintro (((h|h)|h)|h) <;> simp [h])
  rw [he] at hr
  refine computes_append.mpr ⟨hl.drop ha, computes_append.mpr ⟨hd,(hr.drop hb ho).mono ?_⟩⟩
  rintro z (hz|rfl)
  · exact .inl hz
  · exact hw

theorem xor_flatten (u w z p q : Bool) :
    ((((u ^^ w) ^^ p) ^^ z) ^^ q) = ((u ^^ (w ^^ z)) ^^ (p ^^ q)) := by
  cases u <;> cases w <;> cases z <;> cases p <;> cases q <;> rfl

theorem xor_reorder (u w z p q : Bool) :
    ((((u ^^ w) ^^ p) ^^ z) ^^ q) = (((u ^^ z) ^^ w) ^^ (p ^^ q)) := by
  rw [xor_flatten,Bool.xor_comm w z,Bool.xor_assoc u z w]

theorem xor_cancel (u v : Bool) : ((u ^^ v) ^^ v) = u := by
  cases u <;> cases v <;> rfl

/-- If the two outer leaves already have their parity available, merge
the two gates, with arbitrary phases on the three parities. -/
theorem merge_parities {p q : Bool} (h : Minimum S f (g::(A ++ b::B)))
    (ha : Avoids A g.out) (hb : Avoids B g.out) (ho : ¬ Unary g.out f)
    (hw : S w) (hg : ∀ z, g.out z = ((x z ^^ w z) ^^ p))
    (hk : ∀ z, b.out z = ((g.out z ^^ u z) ^^ q))
    (hx : Free S (fun z => x z ^^ u z)) : False := by
  obtain ⟨v,hv,r,hr⟩ := hx
  let a : Gate := ⟨v,w,fun i j => ((r i ^^ j) ^^ (p ^^ q))⟩
  have he : b.out = a.out := by
    funext z
    exact (hk z).trans (by rw [hg,xor_reorder]; exact congrArg (fun t => (t ^^ w z) ^^ (p ^^ q)) (hr z))
  have hd : Legal (reach S A) [a] := ⟨⟨.inl hv,.inl hw⟩,trivial⟩
  have hm := h.optimal _ (private_use h.toComputes ha hb ho hd (.inr ⟨a,List.mem_cons_self,he⟩))
  simp only [List.length_append,List.length_cons,List.length_nil] at hm
  omega

theorem Gate.Parity.other_given (hg : g.Parity) (hu : g.Reads u) :
    ∃ w p, g.Reads w ∧ (∀ z, g.out z = ((u z ^^ w z) ^^ p)) ∧
        ∀ v, g.Reads v → v = u ∨ v = w := by
  obtain ⟨w,p,hw,he,hp⟩ := hg.other hu
  refine ⟨w,p,hw,hp,?_⟩
  intro v hv
  rcases he with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;> rcases hv with a | a
  · exact .inl (a.symm.trans e1)
  · exact .inr (a.symm.trans e2)
  · exact .inr (a.symm.trans e1)
  · exact .inl (a.symm.trans e2)

theorem side_fresh (h : Minimum S f (g::C)) (hx : S x)
    (hp : Free S (fun z => x z ^^ y z)) {p : Bool}
    (he : ∀ z, g.out z = ((x z ^^ w z) ^^ p)) : w ≠ x ∧ w ≠ y := by
  constructor
  · rintro rfl
    exact h.fresh ⟨_,hx,fun b => ((b ^^ b) ^^ p),he⟩
  · rintro rfl
    exact h.fresh (hp.unary (fun b => b ^^ p) he)

theorem Late.no_private (h : Late x y S f (g::(A ++ b::B)))
    (hm : Minimum S f (g::(A ++ b::B))) (hx : S x) (hy : S y)
    (hxy : Free S (fun z => x z ^^ y z)) (hr : g.Reads x) (hpar : g.Parity)
    (ha : Avoids A g.out) (hb : Avoids B g.out) (ho : ¬ Unary g.out f)
    (hread : b.Reads g.out) (hpb : b.Parity) : False := by
  obtain ⟨w,p,hw,he,_⟩ := hpar.other_given hr
  have hw0 := hm.legal.1.mem hw
  obtain ⟨h1,h2⟩ := side_fresh hm hx hxy he
  obtain ⟨u,q,hu,hu',hcases⟩ := hpb.other_given hread
  have hm' := hm.rest.tail
  have hdistinct : u ≠ g.out := by
    intro e
    have hl := hcases _ (.inl rfl)
    have ht := hcases _ (.inr rfl)
    rw [e] at hl ht
    exact hm'.distinct ((hl.elim id id).trans (ht.elim id id).symm)
  have hu0 : reach S A u := by
    rcases hm'.legal.1.mem hu with (h0 | e) | h0
    · exact .inl h0
    · exact False.elim (hdistinct e)
    · exact .inr h0
  by_cases hu1 : u = x
  · subst u
    exact merge_parities hm ha hb ho hw0 he hu' ⟨_,hx,fun v => v ^^ v,fun _ => rfl⟩
  by_cases hu2 : u = y
  · subst u
    exact merge_parities hm ha hb ho hw0 he hu' hxy
  let first : Gate := ⟨w,u,Bool.xor⟩
  let last : Gate := ⟨x,first.out,fun t z => (t ^^ z) ^^ (p ^^ q)⟩
  have heq : b.out = last.out := by
    funext z
    rw [hu',he,xor_flatten]
    rfl
  have hd : Legal (reach S A) [first,last] :=
    ⟨⟨.inl hw0,hu0⟩,⟨.inl (.inl hx),.inr rfl⟩,trivial⟩
  have hw' : reach (reach S A) [first,last] b.out :=
    .inr ⟨last,by simp,heq⟩
  have hnew := private_use hm.toComputes ha hb ho hd hw'
  have hl := h _ hnew (by simp; omega)
  have hfirst : ¬ Mark x y first := by
    simp [Mark,Gate.Reads,first,h1,h2,hu1,hu2]
  have hlast : ¬ Mark x y b := by
    rintro (hr'|hr')
    · rcases hcases _ hr' with eq | eq
      · exact hm.fresh (Free.of_mem (eq ▸ hx))
      · exact hu1 eq.symm
    · rcases hcases _ hr' with eq | eq
      · exact hm.fresh (Free.of_mem (eq ▸ hy))
      · exact hu2 eq.symm
  exact Nat.not_le_of_lt (earlier (.inl hr) hfirst hlast A B last) hl

def Fork (C : Program) (w : Signal) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a.Reads w ∧ b.Reads w

def Sole (C : Program) (w : Signal) (a : Gate) : Prop :=
  ∀ b ∈ C, b.Reads w → b = a

theorem Late.terminal (h : Late x y S f (g::C)) (hm : Minimum S f (g::C)) (hx : S x)
    (hy : S y) (hxy : Free S (fun z => x z ^^ y z)) (hr : g.Reads x)
    (hp : g.Parity) (ho : ¬ Unary g.out f) :
    Fork C g.out ∨ ∃ b ∈ C, b.Reads g.out ∧ Sole C g.out b ∧ Blocks b g.out := by
  by_cases hh : Fork C g.out
  · exact .inl hh
  obtain ⟨b,hb,hrb⟩ := hm.active ho
  have hs : Sole C g.out b := by
    intro a ha hu
    exact Classical.byContradiction fun hn => hh ⟨a,ha,b,hb,hn,hu,hrb⟩
  refine .inr ⟨b,hb,hrb,hs,?_⟩
  rcases hm.rest.kind hb hrb with hpb | he
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem hb
    have nd := List.nodup_append.mp hm.rest.nodup
    have h1 : Avoids A g.out := by
      intro a ha hra
      exact nd.2.2 a ha b List.mem_cons_self (hs _ (List.mem_append_left _ ha) hra)
    have h2 : Avoids B g.out := by
      intro a ha hra
      have := hs _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) hra
      exact (List.nodup_cons.mp nd.2.1).1 (this ▸ ha)
    exact False.elim (h.no_private hm hx hy hxy hr hp h1 h2 ho hrb hpb)
  exact he

end Mod4B2
