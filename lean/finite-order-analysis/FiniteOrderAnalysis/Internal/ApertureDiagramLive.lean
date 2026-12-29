import FiniteOrderAnalysis.Internal.ApertureDiagramPathExt

/-! A genuine simultaneous update at ceiling 3. The class inspected
today was returned by the preceding stage. The replacement class
captures the real present today, not the updated real. -/
namespace Aperture.Names.Mixed.Live
open Z3Source Z3Source.Diagram

variable {M : Henkin 3} {n z : NumTm} {A B C D : Slots 3}
def Body (M : Henkin 3) (n : NumTm) (r X : Nat) (z : NumTm) :=
  Member M .nat n X ↔ Member M .nat z r

def next (M : Henkin 3) (n : NumTm) (A B : Slots 3) :=
  (∀ z, Member M .nat z (B 0) ↔ Fiber M .real (A 1) (A 0) z) ∧
  ∀ t, Member M .real t (B 1) ↔
    ∃ X z, Tag M .real X z t ∧ Body M n (A 0) X z

theorem testBody (M : Henkin 3) {Y : Type} {a : Y → Assign.Map}
    {n z : Y → NumTm} {r X : Y → Nat} (h : Atom a .nat n) (u : Atom a .real r)
    (q : Atom a .real X) (w : Atom a .nat z) :
    Form M a (fun y => Body M (n y) (r y) (X y) (z y)) :=
  Form.iff (Form.mem M (s := .nat) (by decide) h q) (Form.mem M (s := .nat) (by decide) w u)

theorem rule (M : Henkin 3) : Rule M (next M) := by
  intro Y a n A B _ h u v
  have p : Atom a .real (fun y => A y 0) := u 0
  have f : Atom a .cls (fun y => A y 1) := u 1
  have q : Atom a .real (fun y => B y 0) := v 0
  have d : Atom a .cls (fun y => B y 1) := v 1
  refine Form.conj ?_ ?_
  · refine Form.every (s := .nat) (F := fun z y =>
      Member M .nat z (B y 0) ↔ Fiber M .real (A y 1) (A y 0) z) (by decide) ?_
    exact Form.iff (Form.mem M (s := .nat) (by decide) (.fresh _ _) q.old)
      (Form.fiber M (s := .real) (by decide) f.old p.old (.fresh _ _))
  · refine Form.every (s := .real) (F := fun t y =>
      Member M .real t (B y 1) ↔
        ∃ X z, Tag M .real X z t ∧ Body M (n y) (A y 0) X z) (by decide) ?_
    refine Form.iff (Form.mem M (s := .real) (by decide) (.fresh _ _) d.old) ?_
    refine Form.some (s := .real) (a := ext .real a) (F := fun X t =>
      ∃ z, Tag M .real X z t.1 ∧ Body M (n t.2) (A t.2 0) X z) (by decide) ?_
    refine Form.some (s := .nat) (a := ext .real (ext .real a)) (F := fun z t =>
      Tag M .real t.1 z t.2.1 ∧ Body M (n t.2.2) (A t.2.2 0) t.1 z) (by decide) ?_
    exact Form.conj (Form.tag M (s := .real) (by decide) (.old (.fresh _ _))
        (.fresh _ _) (.old (.old (.fresh _ _))))
      (testBody M h.old.old.old p.old.old.old (.old (.fresh _ _)) (.fresh _ _))

theorem uniform (M : Henkin 3) (n : NumTm) (r : Nat) :
    Uniform M .real (Body M n r) :=
  fun h x z => testBody M (h .nat n) (h .real r) x z

theorem total (M : Henkin 3) (n : NumTm) (A : Slots 3) : ∃ B, next M n A B := by
  obtain ⟨B,h⟩ := Uniform.section (Uniform.fiber M (s := .real) (by decide) (A 1))
    (by decide) (A 0)
  obtain ⟨D,d⟩ := Test.comprehension (s := .real) (M := M)
    (P := fun t => ∃ X z, Tag M .real X z t ∧ Body M n (A 0) X z) (by decide)
    (Uniform.image (uniform M n (A 0)) (by decide) (by decide))
  exact ⟨Bridge.cons B (fun _ => D),h,d⟩

theorem lookup (h : next M n A B) (X : Nat) (z : NumTm) :
    Fiber M .real (B 1) X z ↔ Body M n (A 0) X z := by
  constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨Y,w,p,q⟩ := (h.2 t).mp u
    obtain ⟨l,d⟩ := Tag.inj (by decide) (by decide) p v
    exact Uniform.rewrite (uniform M n (A 0)) (by decide) (by decide) l d q
  · intro b
    obtain ⟨t,v⟩ := tagExists M (s := .real) (by decide) (by decide) X z
    exact ⟨t,v,(h.2 t).mpr ⟨X,z,v,b⟩⟩

theorem fixed (p : next M n A C) (q : next M n A D) : Agree M C D := by
  have h : Same M .real (C 0) (D 0) := sameSets M (s := .nat) (by decide) _ _
    fun x => (p.1 x).trans (q.1 x).symm
  have l : Same M .cls (C 1) (D 1) := sameSets M (s := .real) (by decide) _ _
    fun x => (p.2 x).trans (q.2 x).symm
  intro j
  rcases j with ⟨j,t⟩
  change j < 2 at t
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · exact h
  · exact l

theorem deterministic (M : Henkin 3) : Determinate M (next M) := by
  intro n A B C D h p q
  exact fixed p (Rule.change (rule M) h.symm (fun j => Same.refl (fits j) _) q)

-- No extra sort: G is one real name and one class name.
theorem allTimes (M : Henkin 3) (A : Slots 3) :
    ∃ G : Slots 3, Read M G .zero A ∧ ∀ n B C,
      Read M G n B → Read M G n.succ C →
      (∀ z, Member M .nat z (C 0) ↔ Fiber M .real (B 1) (B 0) z) ∧
      (∀ X z, Fiber M .real (C 1) X z ↔
        (Member M .nat n X ↔ Member M .nat z (B 0))) := by
  obtain ⟨G,u⟩ := trajectory M (by decide) (rule M) (total M) (deterministic M) A
  refine ⟨G,u.start (by decide),fun n B C b c => ?_⟩
  have p := Run.effect (by decide) (rule M) u b c
  exact ⟨p.1,lookup p⟩

-- Begin with the empty real and a constantly full class. Then the
-- updated real is full, but the next real is empty. Using the first
-- real as the second input to the returned class gives the opposite bit.
theorem stale (M : Henkin 3) :
    ∃ G A B C : Slots 3, Run M (next M) A G ∧
      Read M G .zero A ∧ Read M G (.succ .zero) B ∧ Read M G (.succ (.succ .zero)) C ∧
      ∀ z, Member M .nat z (B 0) ∧ ¬Member M .nat z (C 0) ∧ Fiber M .real (B 1) (A 0) z := by
  have top : Test M .nat (fun _ => True) :=
    (Form.eq M (s := .nat) (by decide) (Atom.zero _) (Atom.zero _)).iffOf
      (fun _ => ⟨fun _ => trivial,fun _ => Equal.refl (by decide) .zero⟩)
  obtain ⟨a,w⟩ := Test.comprehension (M := M) (s := .nat) (P := fun _ => ¬True)
    (by decide) top.neg
  have all : Uniform M .real (fun _ _ => True) := by
    intro Y a x n _ _ _
    exact (Form.eq M (s := .nat) (by decide) (Atom.zero _) (Atom.zero _)).iffOf
      (fun _ => ⟨fun _ => trivial,fun _ => Equal.refl (by decide) .zero⟩)
  obtain ⟨b,t,_⟩ := Uniform.graph (M := M) (s := .real) (R := fun _ _ => True) all
    (by decide) (by decide)
  let A : Slots 3 := Bridge.cons a (fun _ => b)
  obtain ⟨G,u⟩ := trajectory M (by decide) (rule M) (total M) (deterministic M) A
  have l := Run.start (by decide) u
  obtain ⟨B,e⟩ := reading M G (.succ .zero)
  obtain ⟨C,f⟩ := reading M G (.succ (.succ .zero))
  have p := Run.effect (by decide) (rule M) u l e
  have q := Run.effect (by decide) (rule M) u e f
  have full (z) : Member M .nat z (B 0) := (p.1 z).mpr ((t _ _).mpr trivial)
  have empty (z) : ¬ Member M .nat z (A 0) := fun h => (w z).mp h trivial
  refine ⟨G,A,B,C,u,l,e,f,fun z => ⟨full z,?_,?_⟩⟩
  · intro h
    exact empty z (((lookup p _ z).mp ((q.1 z).mp h)).mp (full .zero))
  · exact (lookup p (A 0) z).mpr ⟨fun h => (empty _ h).elim,fun h => (empty _ h).elim⟩

end Aperture.Names.Mixed.Live
