import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofRecursor

/-! Assemble the uniform finite-cut proof series from actual proof-code
templates. Alpha equations are individually isolated as a separate
syntactic parity interface; they are not assumed by the final intended
reflection theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
namespace OrdinalAnalysis.PAReflection.Source.At
open OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

structure LocalOffsets where
  base : PR 1
  left : PR 2
  right : PR 2

def NormalEqAt (o p q:M) : Prop :=
  G p<ₚo ∧ G q<ₚo ∧
    at2 logicalAlphaRawPR (G p) o=at2 logicalAlphaRawPR (G q) o

def transportPR : PR 4 := logicalAlphaTransportMPAt (.proj 0) (.proj 1) (.proj 2) (.proj 3)

theorem transportValid (o p q c:M)(hc:VProof c p)(hq:VForm q)(he:NormalEqAt o p q):
    VProof (at4 transportPR o p q c) q := by
  let v:=push o (push p (push q (push c Fin.elim0)))
  have eo : eval (.proj 0) v=o:=by rw [Equations.proj];rfl
  have ep : eval (.proj 1) v=p:=by rw [Equations.proj];rfl
  have eq : eval (.proj 2) v=q:=by rw [Equations.proj];rfl
  have ec : eval (.proj 3) v=c:=by rw [Equations.proj];rfl
  have res := logicalAlphaTransportMPAtValid (.proj 0) (.proj 1) (.proj 2) (.proj 3) v
    (by rwa [ep,ec]) (by rwa [eq]) (by rw [ep,eo];exact he.1) (by rw [eq,eo];exact he.2.1)
    (by rw [logicalAlphaNormRead,logicalAlphaNormRead,ep,eq,eo,he.2.2])
  rw [eq] at res
  exact res
structure LocalParity (O:LocalOffsets) (M:Type) [Ops M] [Model M] : Prop where
  jumpClosed : ∀ j a:M,OnlyZero a→OnlyZero (at2 jumpPR (S j) a)
  jumpZeroClosed : ∀ a:M,OnlyZero a→OnlyZero (at2 jumpPR Z a)
  base : ∀ a:M,OnlyZero a→NormalEqAt (at1 O.base a) (at1 (baseForm (.proj 0)) a) (at2 goalPR Z a)
  stepTag : ∀ j a:M,OnlyZero a→ F (G (at2 (stepForm (.proj 0) (.proj 1)) j a))=lit 3
  stepLeft : ∀ j a:M,OnlyZero a→
    NormalEqAt (at2 O.left j a) (at2 goalPR j (at2 jumpPR (S j) a))
      (at2 (impLeft (stepForm (.proj 0) (.proj 1))) j a)
  stepRight : ∀ j a:M,OnlyZero a→
    NormalEqAt (at2 O.right j a) (at2 (impRight' (stepForm (.proj 0) (.proj 1))) j a)
      (at2 goalPR (S j) a)

def baseRun (d:Templates) (O:LocalOffsets) : PR 1 :=
  four transportPR O.base baseFormPR (two goalPR .zero (.proj 0)) (baseProofPR d)

theorem baseRunValid (d:Templates) (O:LocalOffsets)(P:LocalParity O M)(a:M)(ha:OnlyZero a):
    VProof (at1 (baseRun d O) a) (at2 goalPR Z a) := by
  unfold baseRun at1
  rw [fourE,twoE,Equations.zero,Equations.proj]
  exact transportValid _ _ _ _ (baseCodeValid d (.proj 0) (push a Fin.elim0) (by rw [Equations.proj];exact ha.1)) (goalValid (.proj 0) (.proj 1) (push Z (push a Fin.elim0)) (by rw [Equations.proj];exact ha.1)) (P.base _ ha)

def stepRun (d:Templates) (O:LocalOffsets) : PR 3 :=
  let j:PR 3:=.proj 0
  let a:PR 3:=.proj 1
  let c:PR 3:=.proj 2
  let p:=two stepLeftPR j a
  let q:=two stepRightPR j a
  let src:=two goalPR j (two jumpPR (inc j) a)
  let dst:=two goalPR (inc j) a
  let prev:=four transportPR (two O.left j a) src p c
  let e:=four mpPR p q (two (stepProofPR d) j a) prev
  four transportPR (two O.right j a) q dst e

theorem stepRunValid (d:Templates) (O:LocalOffsets)(P:LocalParity O M)(j a c:M)(ha:OnlyZero a)
    (hc:VProof c (at2 goalPR j (at2 jumpPR (S j) a))):
    VProof (at3 (stepRun d O) j a c) (at2 goalPR (S j) a) := by
  let v:=push j (push a Fin.elim0)
  have hs:=stepCodeValid d (.proj 0) (.proj 1) v (by rw [Equations.proj];exact ha.1)
  have hparts:=implicationParts stepFormPR v (proofRead hs).2.2 (P.stepTag _ _ ha)
  have hleft:=transportValid _ _ _ _ hc hparts.1 (P.stepLeft _ _ ha)
  have hmp : VProof (at4 mpPR (at2 stepLeftPR j a) (at2 stepRightPR j a) (at2 (stepProofPR d) j a)
      (at4 transportPR (at2 O.left j a) (at2 goalPR j (at2 jumpPR (S j) a)) (at2 stepLeftPR j a) c)) (at2 stepRightPR j a) := by
    let w:=push (at2 stepLeftPR j a) (push (at2 stepRightPR j a) (push (at2 (stepProofPR d) j a)
      (push (at4 transportPR (at2 O.left j a) (at2 goalPR j (at2 jumpPR (S j) a)) (at2 stepLeftPR j a) c) Fin.elim0)))
    have w0 : eval (.proj 0) w=at2 stepLeftPR j a:=by rw [Equations.proj];rfl
    have w1 : eval (.proj 1) w=at2 stepRightPR j a:=by rw [Equations.proj];rfl
    have w2 : eval (.proj 2) w=at2 (stepProofPR d) j a:=by rw [Equations.proj];rfl
    have w3 : eval (.proj 3) w=at4 transportPR (at2 O.left j a) (at2 goalPR j (at2 jumpPR (S j) a)) (at2 stepLeftPR j a) c:=by rw [Equations.proj];rfl
    have res := mpProofValid (.proj 0) (.proj 1) (.proj 2) (.proj 3) w
      (by
        simp only [mkImp,canonFE,imp,binModel,rawModel,w0,w1,w2]
        have ep:=hparts.2.2
        simp only [mkImp,canonFE,imp,binModel,rawModel] at ep
        change canonFN (pairN (lit 3) (pairN (G (at2 stepLeftPR j a)) (G (at2 stepRightPR j a))))=at2 stepFormPR j a at ep
        rw [ep]
        exact hs)
      (by rw [w3,w0];exact hleft) (by rw [w1];exact hparts.2.1)
    rw [w1] at res
    exact res
  unfold stepRun at3
  simp only [threeEval,twoE,fourE,incE,Equations.proj]
  change VProof (at4 transportPR (at2 O.right j a) (at2 stepRightPR j a) (at2 goalPR (S j) a) _) _
  exact transportValid _ _ _ _ hmp (goalValid (.proj 0) (.proj 1) (push (S j) (push a Fin.elim0)) (by rw [Equations.proj];exact ha.1)) (P.stepRight _ _ ha)

theorem predIterClosed (O:LocalOffsets)(P:LocalParity O M)(n a:M)(ha:OnlyZero a):∀ i,OnlyZero (predM i n a) := by
  apply Model.induction (fun i=>OnlyZero (predM i n a)) (by unfold OnlyZero VForm predM at3;pra_matrix)
  · rwa [predZero]
  · intro i ih
    rw [predSucc]
    by_cases h : n⊖ₚi=Z
    · rw [h];exact P.jumpZeroClosed _ ih
    · rw [←pos h]
      exact P.jumpClosed _ _ ih

def proofIter (d:Templates) (O:LocalOffsets) : PR 3 := .recN
  (one (baseRun d O) (three atPredicatePR .zero (.proj 0) (.proj 1)))
  (three (stepRun d O) (.proj 1) (three atPredicatePR (inc (.proj 1)) (.proj 2) (.proj 3)) (.proj 0))

theorem proofIterZero (d:Templates) (O:LocalOffsets)(n a:M):at3 (proofIter d O) Z n a=at1 (baseRun d O) (predicateAt Z n a) := by
  unfold at3 proofIter
  rw [Equations.recZ,oneE,threeEval,Equations.zero,Equations.proj,Equations.proj,atPredicateExact]
  rfl
theorem proofIterSucc (d:Templates) (O:LocalOffsets)(i n a:M):at3 (proofIter d O) (S i) n a=at3 (stepRun d O) i (predicateAt (S i) n a) (at3 (proofIter d O) i n a) := by
  unfold at3 proofIter
  simp only [Equations.recS,threeEval,incE,Equations.proj]
  change at3 (stepRun d O) i (at3 atPredicatePR (S i) n a) (at3 (proofIter d O) i n a)=_
  rw [atPredicateExact]; rfl

theorem proofIterValid (d:Templates) (O:LocalOffsets)(P:LocalParity O M)(n a:M)(ha:OnlyZero a):∀ i,i≤ₚn→
    VProof (at3 (proofIter d O) i n a) (at2 goalPR i (predicateAt i n a)) := by
  have all:=predIterClosed O P n a ha
  apply Model.induction (fun i=>i≤ₚn→VProof (at3 (proofIter d O) i n a) (at2 goalPR i (predicateAt i n a)))
    (by unfold LEq VProof predicateAt predM at3 at2;pra_matrix)
  · intro _
    rw [proofIterZero]
    exact baseRunValid d O P _ (all _)
  · intro i ih h
    rw [proofIterSucc]
    apply stepRunValid d O P _ _ _ (all _)
    change VProof (at3 (proofIter d O) i n a) (at2 goalPR i (at2 jumpPR (S i) (predicateAt (S i) n a)))
    rw [←predicatePrev i n a h]
    exact ih (leTrans (leStep _) h)

def tiProofPR (d:Templates) (O:LocalOffsets) : PR 2 := three (proofIter d O) (.proj 0) (.proj 0) (.proj 1)
theorem tiProofValid (d:Templates) (O:LocalOffsets)(P:LocalParity O M)(n a:M)(ha:OnlyZero a):
    VProof (at2 (tiProofPR d O) n a) (at2 goalPR n a) := by
  unfold tiProofPR at2
  simp only [threeEval,Equations.proj]
  change VProof (at3 (proofIter d O) n n a) (at2 goalPR n a)
  have h:= proofIterValid d O P n a ha n (leR _)
  rw [predicateTop] at h
  exact h

#print axioms tiProofValid
end OrdinalAnalysis.PAReflection.Source.At
