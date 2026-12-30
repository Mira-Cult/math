import SourceProofTransport.Indexed.StockIndexedSourcePRInferLocal
import SourceProofTransport.Indexed.StockIndexedSourcePRInferQuant
import SourceProofTransport.Indexed.StockIndexedSourcePRSubst
import SourceProofTransport.Indexed.StockIndexedSourcePRBounds
import GuardedSequentEditor.Occurrence.ScopedRoute

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourcePRInferAllHeads
open Aperture.Code Aperture.Bridge Aperture.Batch
open Z3Source
open StockIndexedSourcePRInferTheory (run4 four theoryPR theoryExact wordSeq)
open StockIndexedSourcePRInferQuant (quantPR quantExact childCheck sameChild)
open StockIndexedSourcePRInferLocal (localPR plainExact premise)
open StockIndexedSourcePRSeqWell (seqWfPR seqWfExact)
open StockIndexedSourcePRLift (seqLiftPR seqLiftExact fullLiftPR fullLiftExact)
open StockIndexedSourcePRSubst (fullSubPR fullSubExact)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedSourcePRBounds (srcTag tagRun)
open StockIndexedSourceScopedRoute (child scopedChild)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof decodeNode)

def localAll : PR 4 :=
  let p := PR.proj 0
  let c := PR.proj 1
  let l := PR.proj 2
  let r := PR.proj 3
  ltIf (srcTag p) (constant 19) (four localPR p c l r)
    (ltIf (srcTag p) (constant 23) (three (quantPR seqLiftPR seqWfPR fullSubPR) p c l)
      (two (theoryPR fullLiftPR fullSubPR) p c))

def checkedChild (c : Ctx) (p : Pf) (i : Nat) : Option Seq :=
  (scopedChild (c,p) i).bind (fun q => infer q.1 q.2)

theorem plainChild (c : Ctx) (p : Pf) (admit : StockIndexedSourcePRInferLocal.Plain p) :
    checkedChild c p 0 = (premise p).1.bind (infer c) ∧
      checkedChild c p 1 = (premise p).2.bind (infer c) := by
  cases p <;> try contradiction
  all_goals simp [checkedChild,scopedChild,child,premise]

theorem quantChild (c : Ctx) (p : Pf) (admit : StockIndexedSourcePRInferQuant.Quant p) :
    checkedChild c p 0 = childCheck c p := by
  cases p <;> try contradiction
  all_goals simp [checkedChild,scopedChild,child,childCheck]

theorem wSame (q : Option Seq) : wordSeq q=StockIndexedSourcePRInferLocal.wordSeq q := by
  cases q <;> rfl

theorem localPlain (c : Ctx) (p : Pf) (admit : StockIndexedSourcePRInferLocal.Plain p) :
    run4 localPR (proof p) (vec c) (wordSeq (checkedChild c p 0))
      (wordSeq (checkedChild c p 1)) = wordSeq (infer c p) := by
  rw [(plainChild c p admit).1,(plainChild c p admit).2,wSame,wSame,wSame]
  exact plainExact c p admit

theorem localQuant (c : Ctx) (p : Pf) (admit : StockIndexedSourcePRInferQuant.Quant p) :
    run3 (quantPR seqLiftPR seqWfPR fullSubPR) (proof p) (vec c) (wordSeq (checkedChild c p 0)) =
      wordSeq (infer c p) := by
  rw [quantChild c p admit]
  exact quantExact seqLiftPR seqWfPR fullSubPR seqLiftExact seqWfExact fullSubExact c p admit

theorem localTheory (c : Ctx) (p : Pf) (admit : StockIndexedSourcePRInferTheory.Theoretical p) :
    test (theoryPR fullLiftPR fullSubPR) (proof p) (vec c)=wordSeq (infer c p) :=
  theoryExact fullLiftPR fullSubPR fullLiftExact fullSubExact c p admit

theorem p0 (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (0 : Fin 4)=a := rfl
theorem p1 (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (1 : Fin 4)=b := rfl
theorem p2 (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (2 : Fin 4)=c := rfl
theorem p3 (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (3 : Fin 4)=d := rfl

theorem localRun (p c l r : Nat) :
    run4 localAll p c l r=
      let tag := (decode (p-1)).1
      if tag<19 then run4 localPR p c l r else if tag<23 then
        run3 (quantPR seqLiftPR seqWfPR fullSubPR) p c l
      else test (theoryPR fullLiftPR fullSubPR) p c := by
  unfold run4 localAll
  simp only [runLt,tagRun,constantExact,StockIndexedSourcePRInferTheory.runFour,runThree,runTwo,
    PR.eval,p0,p1,p2,p3,run4]

theorem allLocal (c : Ctx) (p : Pf) :
    run4 localAll (proof p) (vec c) (wordSeq (checkedChild c p 0)) (wordSeq (checkedChild c p 1)) =
      wordSeq (infer c p) := by
  rw [localRun]
  by_cases t : (decode (proof p-1)).1 < 19
  · rw [ite_eq_left t]
    exact localPlain c p (by cases p <;> simp_all [StockIndexedSourcePRInferLocal.Plain,proof,decodeNode])
  rw [ite_eq_right t]
  by_cases u : (decode (proof p-1)).1 < 23
  · rw [ite_eq_left u]
    exact localQuant c p (by cases p <;> simp_all [StockIndexedSourcePRInferQuant.Quant,proof,decodeNode])
  rw [ite_eq_right u]
  exact localTheory c p (by cases p <;> simp_all [StockIndexedSourcePRInferTheory.Theoretical,proof,decodeNode])

#print axioms allLocal
end StockIndexedSourcePRInferAllHeads
