import FiniteOrderAnalysis.Internal.ApertureOmegaColumn

/-! A chain in the repeated comparison projects to a genuine graph
in one selected column. The offset and tail length may both be
nonstandard; induction is on a visible test in the diagram. -/
namespace Aperture.Names.Mixed.Numerics.Cut
open Z3Source Z3Source.Diagram Bridge Formula Levels.Omega

noncomputable section
variable {B : Base} {G m d : Nat}

theorem recForm (B : Base) (G : Nat) :
    Uniform B.table .nat (fun i x => B.table.truth (record G i x)) := by
  intro Y a i x h u v
  exact Form.mem B.table (s := .nat) B.enough (Atom.pair u v) (h .real G)

theorem moveTime {i j x : NumTm} (e : Equal B.table i j)
    (u : B.table.truth (record G i x)) : B.table.truth (record G j x) := by
  have t : Test B.table .nat (fun n => B.table.truth (record G n x)) :=
    recForm B G (root.next .nat) (.fresh _ _) (.old (.fixed .nat x))
  exact Test.subst (P := fun n => B.table.truth (record G n x)) B.low t e u

def tail (B : Base) (G : Nat) (b i v : NumTm) :=
  ∃ x, B.table.truth (record G (.add b i) x) ∧ second (lit B x) = lit B v

theorem tailForm (B : Base) (G : Nat) (b : NumTm) :
    Uniform B.table .nat (tail B G b) := by
  intro Y a i z h u v
  refine Form.some (s := .nat) (F := fun x y =>
    B.table.truth (record G (.add b (i y)) x) ∧ second (lit B x) = lit B (z y)) B.low ?_
  exact Form.conj (recForm B G (h.next .nat) ((h .nat b).add u).old (.fresh _ _))
    (same (Term.here B _).second (Term.atom v.old))

theorem project (B : Base) (G : Nat) (b : NumTm) (g : Single B.table G) :
    ∃ H, Single B.table H ∧ ∀ i y, B.table.truth (record H i y) ↔ tail B G b i y := by
  obtain ⟨H,h,_⟩ := Uniform.graph (s := .nat) (M := B.table)
    (R := tail B G b) (tailForm B G b) B.enough B.enough
  have r : ∀ i y, B.table.truth (record H i y) ↔ tail B G b i y := by
    intro i y
    rw [← h i y]
    refine ⟨fun t => ⟨tag i y,Equal.refl B.enough _,t⟩,?_⟩
    rintro ⟨t,e,w⟩
    exact Member.change (s := .nat) (x := t) (y := tag i y) B.enough e w
  refine ⟨H,⟨?_,?_⟩,r⟩
  · intro i
    obtain ⟨x,u⟩ := g.1 (.add b i)
    exact ⟨raw (second (lit B x)),(r _ _).mpr ⟨x,u,(lit_raw _).symm⟩⟩
  · rintro i y z ⟨f,t⟩
    obtain ⟨x,u,e⟩ := (r _ _).mp f
    obtain ⟨w,l,a⟩ := (r _ _).mp t
    exact lit_eq.mp (e.symm.trans ((congrArg second
      (lit_eq.mpr (g.2 _ x w ⟨u,l⟩))).trans a))

def allAt (B : Base) (G : Nat) (b : NumTm) (a : Q B) (i : NumTm) :=
  ∀ x, B.table.truth (record G (.add b i) x) → first (lit B x) = a

theorem visible (B : Base) (G : Nat) (b : NumTm) (a : Q B) :
    Test B.table .nat (allAt B G b a) := by
  refine Form.every (a := ext .nat base) (s := .nat) (F := fun x z =>
    B.table.truth (record G (.add b z.1) x) → first (lit B x) = a) B.low ?_
  have h := (root.next .nat).next .nat
  exact Form.arr (recForm B G h ((h .nat b).add (.old (.fresh _ _))) (.fresh _ _))
    (same (Term.here B _).first (Term.fixed h _))

theorem fixed (B : Base) (c : Chain B.table (clip d) G) (b t : NumTm)
    (w : B.table.truth (record G b t)) (a : Q B) (e : first (lit B t) = a)
    (l : ∀ k y, B.table.truth (record G k y) → ¬first (lit B y) < a) :
    ∀ i, allAt B G b a i := by
  apply Test.induct B.enough (visible B G b a)
  · intro x p
    have u := moveTime (B := B) (addZero _ B.enough b) p
    exact (congrArg first (lit_eq.mpr (c.1.2 b _ _ ⟨u,w⟩))).trans e
  · intro i ih y q
    have r := moveTime (B := B) (addNext _ B.enough b i) q
    obtain ⟨x,p⟩ := c.1.1 (.add b i)
    have v := (relation_iff B _ _ _).mp (c.2 _ _ _ p r)
    exact (peel v (by rw [ih x p]; exact l _ _ r)).1.trans (ih x p)

theorem selected (B : Base) (c : Chain B.table (clip d) G)
    (b : NumTm) (a : Q B) (f : ∀ i, allAt B G b a i) :
    ∃ j, j ≤ d ∧ ∃ H, Chain B.table (Graded.Wide.program (j+1)) H := by
  obtain ⟨j,u,p⟩ := chooseColumn d a
  obtain ⟨H,h,z⟩ := project B G b c.1
  refine ⟨j,u,H,h,?_⟩
  intro i x y e r
  obtain ⟨v,q,s⟩ := (z _ _).mp e
  obtain ⟨w,t,k⟩ := (z _ _).mp r
  have g := (relation_iff B _ _ _).mp
    (c.2 _ _ _ q (moveTime (B := B) (addNext _ B.enough b i) t))
  have l : ¬first (lit B w) < first (lit B v) := by
    rw [f _ _ t,f _ _ q]
    exact not_lt (le_refl _)
  apply (relation_iff B _ _ _).mpr
  rw [← s,← k,← p _ _ (f _ _ q)]
  exact (peel g l).2

theorem safe (M : Henkin (m+3)) (d : Nat)
    (h : ∀ j, j ≤ d → Terminates M (Graded.Wide.program (j+1))) :
    Terminates M (clip d) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  obtain ⟨a,b,t,w,e,l⟩ := minimum c
  obtain ⟨j,u,H,q⟩ := selected (Colours.model M) c b a
    (fixed (Colours.model M) c b t w a e l)
  exact chain.mpr ⟨H,q⟩ (h j u)
end

end Aperture.Names.Mixed.Numerics.Cut
