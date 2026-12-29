import FiniteOrderAnalysis.Internal.ApertureDiagramSegments

/-! A path uses a single tuple of slot names. Its most recent state
is at position 0. Earlier states stay in its suffix. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {Y : Type} {a : Y → Assign.Map}

abbrev Step (k : Nat) := NumTm → Slots k → Slots k → Prop

def Rule (M : Henkin k) (E : Step k) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {t : Y → NumTm} {A B : Y → Slots k}, Rich a →
    Atom a .nat t → Fields a (signature k) A → Fields a (signature k) B →
      Form M a (fun y => E (t y) (A y) (B y))

def Edge (M : Henkin k) (E : Step k) (H : Slots k) (i t : NumTm) :=
  ∃ A B, Read M H i.succ A ∧ Read M H i B ∧ E t A B

def Path (M : Henkin k) (E : Step k) (A H : Slots k) (n : NumTm) :=
  Read M H n A ∧ ∀ i t, Offset M i t n → Edge M E H i t

def Reach (M : Henkin k) (E : Step k) (A : Slots k) (n : NumTm) (B : Slots k) :=
  ∃ H, Path M E A H n ∧ Read M H .zero B

variable {E : Step k}
theorem Form.someSlots {F : Slots k → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (signature k) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∃ v, F v y) := by
  have h := Form.forSlots (M := M) (a := a) (F := fun w y => ¬F w y)
    (fun l f u => (p l f u).neg)
  exact h.neg.iffOf fun _ => Classical.not_forall_not

theorem Form.edge (r : Rule M E) {H : Y → Slots k} {i t : Y → NumTm}
    (p : Rich a) (h : Fields a (signature k) H) (u : Atom a .nat i) (c : Atom a .nat t) :
    Form M a (fun y => Edge M E (H y) (i y) (t y)) := by
  refine Form.someSlots (F := fun A y =>
    ∃ B, Read M (H y) (i y).succ A ∧ Read M (H y) (i y) B ∧ E (t y) A B) ?_
  intro Z b j l A e
  refine Form.someSlots (F := fun B z =>
    Read M (H (j z)) (i (j z)).succ (A z) ∧ Read M (H (j z)) (i (j z)) B ∧ E (t (j z)) (A z) B) ?_
  intro T _ m v B d
  have w := (h.pull l).pull v
  have q := v (l u)
  exact Form.conj (Form.read M w (Atom.next q) (e.pull v))
    (Form.conj (Form.read M w q d) (r (v.rich (l.rich p)) (v (l c)) (e.pull v) d))

theorem Form.path (g : 2 ≤ k) (r : Rule M E) {A H : Y → Slots k} {n : Y → NumTm}
    (p : Rich a) (u : Fields a (signature k) A) (h : Fields a (signature k) H)
    (w : Atom a .nat n) : Form M a (fun y => Path M E (A y) (H y) (n y)) := by
  refine Form.conj (Form.read M h w u) ?_
  have l : SortTy.nat.level < k := by change 0 < k; omega
  refine Form.every l (F := fun i y => ∀ t, Offset M i t (n y) → Edge M E (H y) i t) ?_
  refine Form.every l (a := ext .nat a) (F := fun t y =>
    Offset M y.1 t (n y.2) → Edge M E (H y.2) y.1 t) ?_
  exact Form.arr (Form.offset M g (.old (.fresh _ _)) (.fresh _ _) w.old.old)
    (Form.edge r ((p.next _).next _) ((h.pull (Lift.next _ _)).pull (Lift.next _ _))
      (.old (.fresh _ _)) (.fresh _ _))

theorem Form.reach (g : 2 ≤ k) (r : Rule M E) {A B : Y → Slots k} {n : Y → NumTm}
    (p : Rich a) (u : Fields a (signature k) A) (w : Atom a .nat n)
    (d : Fields a (signature k) B) :
    Form M a (fun y => Reach M E (A y) (n y) (B y)) := by
  refine Form.someSlots (F := fun H y =>
    Path M E (A y) H (n y) ∧ Read M H .zero (B y)) ?_
  intro Z b j l H h
  exact Form.conj (Form.path g r (l.rich p) (u.pull l) h (l w)) (Form.read M h (.zero _) (d.pull l))

theorem starts (M : Henkin k) (g : 2 ≤ k) (E : Step k) (A : Slots k) :
    Reach M E A .zero A := by
  obtain ⟨H,h⟩ := fillAll M g A
  exact ⟨H,⟨h _,fun _ _ t => (notZero M g _ (Equal.symm g t)).elim⟩,h _⟩

variable {A B C H T : Slots k} {n : NumTm}

theorem advance (g : 2 ≤ k) (r : Rule M E)
    (p : Reach M E A n B) (u : E n B C) : Reach M E A n.succ C := by
  obtain ⟨H,w,e⟩ := p
  obtain ⟨T,v⟩ := extend M g H C
  refine ⟨T,⟨(v.there n A).mpr w.1,?_⟩,v.here⟩
  have l : SortTy.nat.level < k := by change 0 < k; omega
  have d : Test M .nat (fun i => ∀ t, Offset M i t n.succ → Edge M E T i t) := by
    refine Form.every l (a := ext .nat base) (F := fun t y =>
      Offset M y.1 t n.succ → Edge M E T y.1 t) ?_
    have w := (root.next .nat).next .nat
    exact Form.arr (Form.offset M g (.old (.fresh _ _)) (.fresh _ _) (w .nat n.succ))
      (Form.edge r w (Fields.fixed w _ T) (.old (.fresh _ _)) (.fresh _ _))
  apply Test.induct g d
  · intro t h
    have o : Test M .nat (fun q => E q B C) :=
      r (root.next _) (.fresh _ _) (Fields.fixed (root.next _) _ B)
        (Fields.fixed (root.next _) _ C)
    exact ⟨B,C,(v.there .zero B).mpr e,v.here,Test.subst l o (endOffset M g t n h) u⟩
  · intro i _ t h
    obtain ⟨X,Y,b,c,s⟩ := w.2 i t ((offsetStep M g i t n).mp h)
    exact ⟨X,Y,(v.there i.succ X).mpr b,(v.there i Y).mpr c,s⟩

theorem iteration (M : Henkin k) (g : 2 ≤ k) (r : Rule M E)
    (next : ∀ n B, ∃ C, E n B C) (A : Slots k) : ∀ n, ∃ B, Reach M E A n B := by
  have h : Test M .nat (fun n => ∃ B, Reach M E A n B) := by
    refine Form.someSlots (a := ext .nat base)
      (F := fun B y => Reach M E A y.1 B) ?_
    intro Z b j l B d
    have f := l.rich (root.next _)
    exact Form.reach g r f (Fields.fixed f _ A) (l (.fresh _ _)) d
  apply Test.induct g h
  · exact ⟨A,starts M g E A⟩
  · rintro n ⟨B,hb⟩
    obtain ⟨C,t⟩ := next n B
    exact ⟨C,advance g r hb t⟩

end Aperture.Names.Mixed
