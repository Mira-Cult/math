import StockD4SourceHeight

/-! One exact equation for all29 actual old context-indexed inference
heads, with each required proper child independently rerooted at its true
scoped source key. This does not assert that inference succeeded. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4InferChildEquation
open Bridge Code StockSponsor.PRA
open StockD4LeafInfer (roh)
open StockD4InferReroot (seen rhs)
open StockD4SourceHeight (readiness_original height_and_grammar)
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRRoute (stateChildPR)
open StockIndexedSourcePRInferRoot (wholeInfer inferenceStep)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockModelCutInferRow (input4)
open StockModelReverseHeap (child)
open StockIndexedUnifiedPRPaint (pushPR)
open StockModelSourceRows (arm)
variable {M : Type} [Ops M] [Model M]

def childTable : PR 3 :=
  let k := two stateChildPR (pair (.proj 1) (.proj 0)) (.proj 2)
  let w := one pred k
  chooseZero k .zero
    (one wholeInfer (pushPR (one first w) (pushPR (one second w) .zero)))

theorem child_eval (p c a : M) :
    at3 childTable p c a =
      let v := at2 stateChildPR (pairN c p) a
      cond v Z (at1 wholeInfer (roh (G (P v)) (F (P v)))) := by
  let v := push p (push c (push a Fin.elim0))
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = a := rfl
  change eval childTable v = _
  unfold childTable pushPR roh
  simp only [chooseE,twoE,pairE,oneE,incE,Equations.proj,Equations.zero,v0,v1,v2,predE,fE,gE]
  rfl

theorem same (p c a : M) (parse : Parsed .proof p) (bit : a = Z ∨ a = O) :
    at3 childTable p c a = arm (roh p c) O c p a := by
  let r := roh p c
  let v := at2 stateChildPR (pairN c p) a
  have hr := readiness_original p c parse
  have seen0 := StockD4CutReroot.at_root p c
  have hi := StockD4CutReroot.root_fits p c
  rw [child_eval]
  unfold arm
  change cond v Z _ = cond v Z _
  by_cases e : v = Z
  · rw [e,condZ,condZ]
  · rw [condNZ e,condNZ e]
    have ready := (hr O hi (by rw [seen0]; exact Equations.nz _)).2 a bit
    rw [seen0,predS] at ready
    have low := (ready e).1
    have quality := (height_and_grammar p c a parse bit e).1
    let cp := G (P v)
    let cc := F (P v)
    have eq : v = S (pairN cc cp) := by
      change v = S (pairN (F (P v)) (G (P v)))
      rw [StockPairRaw.pair_eta,pos e]
    have scopeA : seen r (child O a) = v := by
      unfold seen
      rw [StockModelScopeChild.exact r O a bit oneNeZero]
      change cond (seen r O) Z (at2 stateChildPR (P (seen r O)) a) = _
      rw [seen0,condS,predS]
    have scopeB := StockD4CutReroot.at_root cp cc
    change at1 wholeInfer (roh cp cc) = rhs r (child O a)
    rw [StockD4CutReroot.root_rhs]
    symm
    apply StockD4InferReroot.exact r (roh cp cc) (child O a) O hr
      (readiness_original cp cc quality) low (StockD4CutReroot.root_fits cp cc)
    · rw [scopeA]
      exact e
    · exact scopeA.trans (eq.trans scopeB.symm)

theorem whole (p c : M) (parse : Parsed .proof p) :
    at1 wholeInfer (roh p c) =
      eval localAll (input4 p c (at3 childTable p c Z) (at3 childTable p c O)) := by
  let r := roh p c
  have env := StockD4CutReroot.at_root p c
  have root : at2 StockIndexedSourcePRHeap.scopePR O r = S (pairN c p) := env
  have hr := readiness_original p c parse
  have hi := StockD4CutReroot.root_fits p c
  have ready := (hr O hi (by rw [env]; exact Equations.nz _)).2
  rw [env,predS] at ready
  rw [StockD4CutReroot.root_rhs]
  unfold rhs
  rw [StockModelSourceRows.exact r O c p oneNeZero hi root
    (fun a bit h => (ready a bit h).1),same p c Z parse (.inl rfl),same p c O parse (.inr rfl)]
 
theorem source (p c b : M) (parse : Parsed .proof p) :
    at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) =
      eval localAll (input4 p c (at3 childTable p c Z) (at3 childTable p c O)) := by
  rw [StockModelCutRootSequent.infer_model]
  exact whole p c parse

#print axioms child_eval
#print axioms whole
#print axioms source
end Aperture.PRA.StockD4InferChildEquation
