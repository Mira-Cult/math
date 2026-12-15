import AperturePortCodes
import ApertureHeightUnion

/-! Same-level comparison for all binary and positive-certificate
inputs, then the fixed-clock and finite-union calibrations. -/
namespace Aperture.PositivePort
open Z3Source Z3Source.Diagram Bridge Names Names.Mixed.Numerics Descent Tree
variable {k : Nat}

def BinaryChecked (k : Nat) (p : PR 2) :=
  ∃ d, infer (Ctx.empty k) d = some ⟨[],[WO (Formula.formula p)]⟩

def pad (p : PR 2) : PR 3 := Code.two p (.proj 1) (.proj 2)

theorem padRun (p : PR 2) (y x : Nat) : E (pad p) y x ↔ test p y x = 1 := by
  constructor
  · rintro ⟨t,w⟩
    rw [eval3,pad,Code.runTwo] at w
    exact w
  · intro h
    refine ⟨0,?_⟩
    rw [eval3,pad,Code.runTwo]
    exact h

theorem padIn (B : Base) (p : PR 2) (t y x : NumTm) :
    B.table.truth (accept (pad p) t y x) ↔ B.table.truth (relation p y x) := by
  rw [successful (B := B),read (B := B),run,pad,evTwo,Mixed.Numerics.evProj,Mixed.Numerics.evProj]
  rfl

theorem padChecked (g : 2 ≤ k) (p : PR 2) (h : BinaryChecked k p) : Checked k (pad p) := by
  apply (checkedIff _ g).mpr
  intro M G H
  obtain ⟨i,x,y,a,b,c⟩ := (iffStock p g).mp h M G H
  exact ⟨i,x,y,a,b,fun ⟨u,w⟩ => c ((padIn ⟨k,g,M⟩ p u y x).mp w)⟩

def guide (f : Nat → Nat) : Tree Nat → Tree Nat
  | .leaf => .leaf
  | .node v => .node fun i => guide f (v (f i))

theorem guideLe (f : Nat → Nat) (t : Tree Nat) : guide f t ≼ t := by
  induction t with
  | leaf => exact True.intro
  | node v ih => exact fun i => ⟨f i,ih (f i)⟩

theorem guideEq (a b : Order) (f : Nat → Nat) (e : ∀ y x, b.lt (f y) (f x) ↔ a.lt y x) :
    guide f (descent b) = descent a := by
  unfold descent
  rw [guide]
  congr 1
  funext x
  induction x using a.wf.induction with
  | h x ih =>
    rw [checkEq b,guide,checkEq a]
    congr 1; funext y
    by_cases l : a.lt y x
    · rw [ite_eq_left ((e y x).mpr l),ite_eq_left l];exact ih y l
    · rw [ite_eq_right (mt (e y x).mp l),ite_eq_right l];rfl

end Aperture.PositivePort

namespace Aperture.PositivePort
open Z3Source Bridge Descent Tree Tier.Source
variable {k : Nat} {p : PR 3}

/-- The typed checker accepts each translated proof. A proof need not
be computably selected by the Henkin argument giving its existence. -/
def Recoded (k : Nat) (p : PR 3) (q : Pf) :=
  infer (Ctx.empty k) q = some ⟨[],[WO (Formula.formula (comparator p))]⟩

theorem transfer (g : 2 ≤ k) (s : Checked k p) : ∃ q, Recoded k p q :=
  recode g p (flag p) Code.first (witness p) s

def portInput (l : Laws p) {q : Pf} (h : Recoded k p q) : Levels.Present k where
  toInput := ⟨comparator p,q,h⟩
  binary := binary p
  irreflexive := irreflexive l
  transitive := transitive l
  linear := linear l

/-- No external well-foundedness premise: pull back the order certified
by the stock translated checker along strictly increasing input codes. -/
theorem wellFounded (g : 2 ≤ k) (s : Checked k p) (l : Laws p) : WellFounded (E p) := by
  obtain ⟨d,h⟩ := transfer g s
  let i : Target.Input k := ⟨_,d,h⟩
  have r : WellFounded (fun y x => test (comparator p) y x = 1) := Target.wellFounded i
  have a : ∀ z, ∀ x, mark l x = z → Acc (E p) x := by
    intro z
    induction z using r.induction with
    | h z ih =>
      rintro x rfl
      exact .intro x fun y f => ih _ ((realizes l _ _).mpr f) y rfl
  exact ⟨fun x => a _ _ rfl⟩

noncomputable def source (g : 2 ≤ k) (s : Checked k p) (l : Laws p) : Order where
  lt := E p
  test := fun _ _ => Classical.propDecidable _
  irrefl := l.irreflexive
  trans := l.trans
  total := l.linear
  wf := wellFounded g s l

theorem sameGuide (g : 2 ≤ k) (s : Checked k p) (l : Laws p) {q} (h : Recoded k p q) :
    guide (mark l) (descent (Levels.order (portInput l h))) = descent (source g s l) :=
  guideEq _ _ _ (realizes l)

theorem portTree (g : 2 ≤ k) (s : Checked k p) (l : Laws p) {q} (h : Recoded k p q) :
    let i := (portInput l h).toInput
    guide (mark l) (Target.tree i false) = descent (source g s l) ∧
      descent (source g s l) ≼ Graded.cap (Target.budget i).1 (Target.budget i).2 false := by
  have e := Target.orderCap (portInput l h).toInput (Levels.order (portInput l h))
    (fun _ _ => Iff.rfl)
  have r := guideLe (mark l) (descent (Levels.order (portInput l h)))
  rw [sameGuide g s l h] at r
  exact ⟨(congrArg (guide (mark l)) e.1).trans (sameGuide g s l h),Tree.trans r e.2⟩

def BinaryBound (k : Nat) (u : Tree Nat) :=
  ∀ i : Levels.Present k, descent (Levels.order i) ≼ u

def PositiveBound (g : 2 ≤ k) (u : Tree Nat) :=
  ∀ (p : PR 3) (s : Checked k p) (l : Laws p), descent (source g s l) ≼ u

def RecodedBound (k : Nat) (u : Tree Nat) :=
  ∀ (p : PR 3), Checked k p → ∀ (l : Laws p) (q : Pf) (h : Recoded k p q),
    descent (Levels.order (portInput l h)) ≼ u

theorem forget (k : Nat) (u : Tree Nat) : BinaryBound k u → RecodedBound k u :=
  fun bound _ _ l _ h => bound (portInput l h)

theorem restrict (g : 2 ≤ k) (u : Tree Nat) : RecodedBound k u → PositiveBound g u := by
  intro bound p s l
  obtain ⟨q,h⟩ := transfer g s
  have r := guideLe (mark l) (descent (Levels.order (portInput l h)))
  rw [sameGuide g s l h] at r
  exact Tree.trans r (bound p s l q h)

theorem ignore (g : 2 ≤ k) (u : Tree Nat) : PositiveBound g u → BinaryBound k u := by
  intro bound i
  have s := padChecked g i.code ⟨i.proof,i.checked⟩
  have l : Laws (pad i.code) := {
    irreflexive := fun x e => i.irreflexive x ((padRun _ _ _).mp e)
    trans := fun a b => (padRun _ _ _).mpr (i.transitive
      ((padRun _ _ _).mp a) ((padRun _ _ _).mp b))
    linear := fun x y => by rw [padRun,padRun]; exact i.linear x y }
  have h : source g s l = Levels.order i := orderExt (padRun i.code)
  rw [← h]
  exact bound _ s l

theorem proofFamily (g : 2 ≤ k) (u : Tree Nat) : BinaryBound k u ↔ PositiveBound g u :=
  ⟨fun b => restrict g u (forget k u b),ignore g u⟩

theorem recodedFamily (g : 2 ≤ k) (u : Tree Nat) : PositiveBound g u ↔ RecodedBound k u :=
  ⟨fun b => forget k u (ignore g u b),restrict g u⟩

theorem fixed (kg : 3 ≤ k) (full : Bool) (u : Tree Nat) :
    Levels.level k full ≼ u ↔ PositiveBound (Nat.le_trans (by decide) kg) u :=
  (Levels.strict kg full u).trans (proofFamily _ u)

theorem horizon (full : Bool) (u : Tree Nat) :
    Levels.horizon full ≼ u ↔ ∀ k, ∀ kg : 3 ≤ k, PositiveBound (Nat.le_trans (by decide) kg) u := by
  rw [Levels.horizonSpec]
  exact ⟨fun b k kg => (fixed kg full u).mp (b k kg),
    fun b k kg => (fixed kg full u).mpr (b k kg)⟩

def InUnion (p : PR 3) (d : Pf) :=
  ∃ k, infer (Ctx.empty k) d = some ⟨[],[WO (positive p)]⟩

theorem support {d} (h : InUnion p d) : Checked (Support.level d) p :=
  ⟨d,(Support.finiteSupport d _).mpr h⟩

theorem union (full : Bool) (u : Tree Nat) :
    Levels.horizon full ≼ u ↔ ∀ (p : PR 3) (d : Pf) (h : InUnion p d) (l : Laws p),
      descent (source (Nat.le_trans (by decide) (Nat.le_max_left 3 _)) (support h) l) ≼ u := by
  rw [horizon]
  constructor
  · exact fun b p d h l => b _ (Nat.le_max_left _ _) p (support h) l
  · intro b k kg p s l
    obtain ⟨d,e⟩ := s
    let h : InUnion p d := ⟨k,e⟩
    have eq : source (Nat.le_trans (by decide) kg) (show Checked k p from ⟨d,e⟩) l =
        source (Nat.le_trans (by decide) (Nat.le_max_left 3 _)) (support h) l :=
      orderExt fun _ _ => Iff.rfl
    rw [eq]
    exact b p d h l

end Aperture.PositivePort
