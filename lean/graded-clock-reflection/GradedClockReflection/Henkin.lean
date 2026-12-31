import GradedClockReflection.Matrix
import OriginalSeedRecoder.Arithmetic.PRANative
import StockProvability.HenkinPRA
import FiniteOrderAnalysis.Internal.ApertureDiagramExact

/-! The actual controlled driver in arbitrary source Henkin models.
A permanently accepted run produces a definable descending graph,
without assuming that the internal numerical parameters are standard.
-/
namespace GradedClockReflection.Henkin
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.Graded
open Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.PRA
open GradedClockReflection.Matrix
noncomputable section

def addressPR : PR 2 := Aperture.Code.inc Aperture.Graded.PrimitiveDescent.Encoded.fixed

theorem addressAt {X : Type} [Ops X] [Model X] (b n : X) :
    at2 addressPR n b = consN (F b) (History.word reverseDigits b n) := by
  unfold addressPR at2
  rw [incE]
  change Aperture.PRA.S (at2 Aperture.Graded.PrimitiveDescent.Encoded.fixed n b) = _
  rw [fixedAt]
  rfl

theorem comparedAddresses {X : Type} [Ops X] [Model X] (b n : X) :
    at2 Aperture.Code.compareWords (at2 addressPR (Aperture.PRA.S n) b) (at2 addressPR n b) = O := by
  rw [addressAt,addressAt]
  apply skipSuccess (a := History.event reverseDigits b n) (u := Z) (i := Aperture.PRA.S n)
  · rw [History.runFirst,skipEq,History.skipTrace (privateTrace b)]
  · exact leTrans (History.enough (privateTrace b) (Aperture.PRA.S n))
      (leTrans (leStep _) (consGrows _ _))

theorem internalLegalStep {X : Type} [Ops X] [Model X] (g : Nat) (b n : X)
    (h : at1 (Wide.legalCode g) (at2 addressPR n b) = O)
    (h' : at1 (Wide.legalCode g) (at2 addressPR (Aperture.PRA.S n) b) = O) :
    at2 (Wide.program g) (at2 addressPR (Aperture.PRA.S n) b) (at2 addressPR n b) = O := by
  let x := at2 addressPR n b
  let y := at2 addressPR (Aperture.PRA.S n) b
  have hx : at1 (Wide.legalCode g) x = O := h
  have hy : at1 (Wide.legalCode g) y = O := h'
  change at2 (Wide.program g) y x = O
  unfold at2 Wide.program
  simp only [pra_eval]
  rw [hy,hx]
  simp only [O,condS]
  exact comparedAddresses b n

def graphPred {k : Nat} (M : Henkin k) (f : PR 2) (b z : NumTm) :=
  ∃ i y : NumTm, Graph M f (terms i (terms b Fin.elim0)) y ∧ Equal M (tag i y) z

theorem graphPredFormula {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (f : PR 2) (b : NumTm) :
    Test M .nat (graphPred M f b) := by
  unfold Test graphPred
  refine Form.some (s := .nat) (F := fun i (z : NumTm × Unit) =>
    ∃ y : NumTm, Graph M f (terms i (terms b Fin.elim0)) y ∧ Equal M (tag i y) z.1)
    (by simp [SortTy.level]; omega) ?_
  refine Form.some (s := .nat) (F := fun y (z : NumTm × (NumTm × Unit)) =>
    Graph M f (terms z.1 (terms b Fin.elim0)) y ∧ Equal M (tag z.1 y) z.2.1)
    (by simp [SortTy.level]; omega) ?_
  apply Form.conj
  · apply Form.graph M hk f _ (Atom.fresh .nat _)
    intro j
    cases j using Fin.cases with
    | zero => exact (Atom.fresh .nat (ext .nat base)).old
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (Atom.fixed .nat b).old.old.old
      | succ j => exact Fin.elim0 j
  · exact Form.eq M (s := .nat) (by simp [SortTy.level]; omega)
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old) (Atom.fresh .nat _))
      ((Atom.fresh .nat base).old.old)

/-- Definable graph of a fixed PR program on arbitrary internal number
parameters, expressed by the actual square-pair graph coordinates. -/
theorem graphSet {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (f : PR 2) (b : NumTm) :
    ∃ G : Nat, ∀ i x : NumTm, M.truth (record G i x) ↔
      Graph M f (terms i (terms b Fin.elim0)) x := by
  obtain ⟨G,hG⟩ := (graphPredFormula M hk f b).comprehension
    (by simp [SortTy.level]; omega)
  refine ⟨G,fun i x => ?_⟩
  change Member M .nat (tag i x) G ↔ _
  rw [hG]
  constructor
  · rintro ⟨j,y,hj,e⟩
    obtain ⟨hi,hx⟩ := tagInjective M hk _ _ _ _ e
    exact Graph.output (Graph.input hj hk (Coequal.cons hi (Coequal.refl hk _))) hk hx
  · intro h
    exact ⟨i,x,h,Equal.refl hk _⟩

theorem graphValue (B : Base) (f : PR 2) (b : Q B) (i x : NumTm)
    (h : Graph B.table f (terms i (terms (raw b) Fin.elim0)) x) :
    at2 f (Numerics.lit B i) b = Numerics.lit B x := by
  have e := (correct (B:=B)).mp h
  rw [liftArgs,liftArgs,lit_raw] at e
  have e0 : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 := by
    funext j; exact Fin.elim0 j
  rw [e0] at e
  exact e

theorem noDefinableDescent (B : Base) (p f : PR 2) (hp : Terminates B.table p)
    (b : Q B) (h : ∀ i : Q B, at2 p (at2 f (Aperture.PRA.S i) b) (at2 f i b) = O) : False := by
  obtain ⟨G,hG⟩ := graphSet B.table B.enough f (raw b)
  apply (chain.mpr ⟨G,?_⟩) hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,hx,_⟩ := total B.table B.enough f (terms i (terms (raw b) Fin.elim0))
    exact ⟨x,(hG i x).mpr hx⟩
  · intro i x y hh
    exact unique B.enough ((hG i x).mp hh.1) ((hG i y).mp hh.2)
  · intro i x y hx hy
    have ex := graphValue B f b i x ((hG i x).mp hx)
    have ey := graphValue B f b i.succ y ((hG i.succ y).mp hy)
    have he := h (Numerics.lit B i)
    rw [praSucc,←lit_next,ey,ex] at he
    change Graph B.table p (terms y (terms x Fin.elim0)) (.succ .zero)
    apply (correct (B:=B)).mpr
    rw [liftArgs,liftArgs,lit_next,lit_zero]
    have e0 : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 := by
      funext j; exact Fin.elim0 j
    rw [e0]
    change at2 p (Numerics.lit B y) (Numerics.lit B x) = Numerics.S 0
    rw [←praZero B,←praSucc]
    exact he

/-- For whichever source theory proves the rooted width order
well-founded, all internal seeds terminate under the fixed driver.
This is substantially stronger than external numerical truth. -/
theorem internalControlled (B : Base) (g : Nat)
    (hp : Terminates B.table (Wide.program g)) (b : Q B) :
    ∃ n : Q B, at1 (Wide.legalCode g) (at2 addressPR n b) ≠ O := by
  apply Classical.byContradiction
  intro hn
  have all (n : Q B) : at1 (Wide.legalCode g) (at2 addressPR n b) = O :=
    Classical.byContradiction (fun no => hn ⟨n,no⟩)
  exact noDefinableDescent B _ addressPR hp b
    (fun n => internalLegalStep g b n (all n) (all (Aperture.PRA.S n)))

#print axioms internalLegalStep
#print axioms graphSet
#print axioms noDefinableDescent
#print axioms internalControlled
end
end GradedClockReflection.Henkin
