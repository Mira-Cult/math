import OrdinalAnalysisAdaptersOrbitPositionsTyped436.AbstractClassTrees
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeRules
import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherentHelpers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition

/-- Admitted labels of the original numerical index, without adding a
new ordinal or comparison to the raw term calculus. -/
abbrev Tags (I : Index) := {i:Nat // I.valid i=true}
def beforeTag {I : Index} (a b : Tags I) : Prop := I.before a.val b.val=true
instance {I : Index} : DecidableRel (@beforeTag I) := fun _ _=>inferInstanceAs (Decidable (_=true))
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I))

/-- Shape relation to the literal finite raw term and branch calculus.
A high branch tests every abstract lower-class input represented by a
finite term in that class. An arbitrary abstract function value is not
itself read as an ordinal or finite code. -/
noncomputable def shapeRaw (a : Tags I) (lower : ∀ b,beforeTag b a→RawTerm→ClassTree wf b→Prop) :
    RawTree {b : Tags I // beforeTag b a} (fun b=>ClassTree wf b.val) → RawTerm→Prop :=
  RawTree.rec (motive:=fun _=>RawTerm→Prop)
    (fun t=>t=.zero)
    (fun _ rep t=>domain C t=.successor ∧ rep (branch C t (.num 0)))
    (fun _ rep t=>domain C t=.numeric ∧ ∀ n,rep n (branch C t (.num n)))
    (fun b _ rep t=>domain C t=.high b.val.val ∧ ∀ x p,lower b.val b.property x p→ rep p (branch C t (.high x)))

noncomputable def RawShape (a : Tags I) : RawTerm→ClassTree wf a→Prop :=
  wf.fix (C:=fun a=>RawTerm→ClassTree wf a→Prop)
    (fun b lower t x=>shapeRaw C wf b lower (x.unroll wf) t) a

theorem rawShapeEq (a : Tags I) (t : RawTerm) (x : ClassTree wf a) :
    RawShape C wf a t x ↔ shapeRaw C wf a (fun b _=>RawShape C wf b) (x.unroll wf) t := by
  unfold RawShape; rw [WellFounded.fix_eq]

theorem shapeZero (a : Tags I) (t : RawTerm) : RawShape C wf a t (ClassTree.zero wf a) ↔ t=.zero := by
  rw [rawShapeEq C wf,ClassTree.zero,ClassTree.unrollRoll]; rfl

theorem shapeSucc (a : Tags I) (t : RawTerm) (x : ClassTree wf a) :
    RawShape C wf a t (ClassTree.succ wf x) ↔ domain C t=.successor ∧ RawShape C wf a (branch C t (.num 0)) x := by
  rw [rawShapeEq C wf,ClassTree.succ,ClassTree.unrollRoll]
  exact ⟨fun h=>⟨h.1,(rawShapeEq C wf a _ _).mpr h.2⟩,fun h=>⟨h.1,(rawShapeEq C wf a _ _).mp h.2⟩⟩

theorem shapeNum (a : Tags I) (t : RawTerm) (x : Nat→ClassTree wf a) :
    RawShape C wf a t (ClassTree.num wf x) ↔ domain C t=.numeric ∧ ∀ n,RawShape C wf a (branch C t (.num n)) (x n) := by
  rw [rawShapeEq C wf,ClassTree.num,ClassTree.unrollRoll]
  exact ⟨fun h=>⟨h.1,fun n=>(rawShapeEq C wf a _ _).mpr (h.2 n)⟩,fun h=>⟨h.1,fun n=>(rawShapeEq C wf a _ _).mp (h.2 n)⟩⟩

theorem shapeHigh {a b : Tags I} (h : beforeTag b a) (t : RawTerm) (f : ClassTree wf b→ClassTree wf a) :
    RawShape C wf a t (ClassTree.high wf h f) ↔ domain C t=.high b.val ∧
      ∀ x p,RawShape C wf b x p→RawShape C wf a (branch C t (.high x)) (f p) := by
  rw [rawShapeEq C wf,ClassTree.high,ClassTree.unrollRoll]
  exact ⟨fun q=>⟨q.1,fun x p h=>(rawShapeEq C wf a _ _).mpr (q.2 x p h)⟩,fun q=>⟨q.1,fun x p h=>(rawShapeEq C wf a _ _).mp (q.2 x p h)⟩⟩

theorem shapeRawReclass {a b : Tags I} (inc : ∀ c,beforeTag c a→beforeTag c b)
    (x : RawTree {c:Tags I // beforeTag c a} (fun c=>ClassTree wf c.val)) (t : RawTerm) :
    shapeRaw C wf b (fun c _=>RawShape C wf c) (x.reclass wf inc) t ↔
      shapeRaw C wf a (fun c _=>RawShape C wf c) x t := by
  induction x generalizing t with
  | zero=>rfl
  | succ x ih=>
    rw [RawTree.reclass]
    change (domain C t=.successor ∧ shapeRaw C wf b (fun c _=>RawShape C wf c) (x.reclass wf inc) (branch C t (.num 0))) ↔
      domain C t=.successor ∧ shapeRaw C wf a (fun c _=>RawShape C wf c) x (branch C t (.num 0))
    rw [ih]
  | num f ih=>
    rw [RawTree.reclass]
    change (domain C t=.numeric ∧ ∀ n,shapeRaw C wf b (fun c _=>RawShape C wf c) ((f n).reclass wf inc) (branch C t (.num n))) ↔
      domain C t=.numeric ∧ ∀ n,shapeRaw C wf a (fun c _=>RawShape C wf c) (f n) (branch C t (.num n))
    simp only [ih]
  | high i f ih=>
    rw [RawTree.reclass]
    change (domain C t=.high i.val.val ∧ ∀ x p,RawShape C wf i.val x p→shapeRaw C wf b (fun c _=>RawShape C wf c) ((f p).reclass wf inc) (branch C t (.high x))) ↔
      domain C t=.high i.val.val ∧ ∀ x p,RawShape C wf i.val x p→shapeRaw C wf a (fun c _=>RawShape C wf c) (f p) (branch C t (.high x))
    simp only [ih]

theorem shapeReclass {a b : Tags I} (inc : ∀ c,beforeTag c a→beforeTag c b) (x : ClassTree wf a) (t : RawTerm) :
    RawShape C wf b t (ClassTree.reclass wf inc x) ↔ RawShape C wf a t x := by
  rw [rawShapeEq C wf,rawShapeEq C wf,ClassTree.reclass,ClassTree.unrollRoll]
  exact shapeRawReclass C wf inc _ _

#print axioms RawShape
#print axioms shapeReclass
end NativeLongAsk.IterativeCollapseTerms.Abstract
