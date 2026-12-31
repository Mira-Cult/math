import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTableSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawConsTerm (i a t : Term) : Term :=
  rawCompile (embed consPR) (.lam CN (NativeLongAsk.numeral 0))
    (.lam CN (.lam CN (NativeLongAsk.numeral 0)))
    (Fin.cases i (Fin.cases a (fun _=>t)))

theorem rawConsTermSub (i a t : Term) (f : Nat→Term) :
    (rawConsTerm i a t).sub f=rawConsTerm (i.sub f) (a.sub f) (t.sub f) := by
  unfold rawConsTerm
  rw [rawCompileSub]
  simp only [Term.sub,canonicalNumeralSub]
  congr 1
  funext k
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) k

theorem rawConsTermRep (i a t : Term) (j b s : Nat)
    (hi : NumRep j i) (ha : NumRep b a) (ht : NumRep s t) :
    NumRep (Aperture.Batch.encode j (Aperture.Batch.encode b s)+1) (rawConsTerm i a t) := by
  have h:=rawCompileRep (embed consPR) _ _ (fun _=>0) (fun _ _=>0) zeroMaskRawRep zeroCmpRawRep
    (Fin.cases i (Fin.cases a (fun _=>t))) (cons j (cons b (cons s Fin.elim0)))
    (fun k=>Fin.cases hi (fun l=>Fin.cases ha (fun m=>Fin.cases ht (fun q=>Fin.elim0 q) m) l) k)
  have e:=evalSpecialize (embed consPR) (.zero : PR 1) (.zero : PR 2) (cons j (cons b (cons s Fin.elim0)))
  rw [specializeEmbed] at e
  change consPR.eval (cons j (cons b (cons s Fin.elim0))) =
    eval (embed consPR) (fun _=>0) (fun _ _=>0) (cons j (cons b (cons s Fin.elim0))) at e
  rw [←e] at h
  simp only [consPR,runInc,runPair,PR.eval,cons,Fin.cases_zero] at h
  exact h

def rawRepeatStep (i a : Term) : Term :=
  .lam CN (rawConsTerm (i.ren (·+1)) (a.ren (·+1)) (.var 0))
def rawRepeatTerm (i a n : Term) : Term :=
  .app (.app (.spec n CN) (rawRepeatStep i a)) (NativeLongAsk.numeral 0)

def repeatCode (i a : Nat) : Nat→Nat
  | 0=>0
  | n+1=>Aperture.Batch.encode i (Aperture.Batch.encode a (repeatCode i a n))+1

theorem repeatCodeTermExact (i a n : Tm g Δ Γ CN) :
    (repeatCodeTerm i a n).term=rawRepeatTerm i.term a.term n.term := by
  rw [repeatCodeTerm,cnIterTerm,cnTerm]
  rfl

theorem rawRepeatStepApply (i a t : Term) (vt : Value t) :
    Silent (.app (rawRepeatStep i a) t) (rawConsTerm i a t) := by
  have h:=silentBeta CN (rawConsTerm (i.ren (·+1)) (a.ren (·+1)) (.var 0)) vt
  unfold Term.plug at h
  simp only [rawConsTermSub,termSubRen,termSubId,Term.sub] at h
  exact h

theorem rawRepeatTermRep (i a n : Term) (j b k : Nat)
    (hi : NumRep j i) (ha : NumRep b a) (hn : NumRep k n) :
    NumRep (repeatCode j b k) (rawRepeatTerm i a n) := by
  have iter : ∀ k, ∃ z, ValueIteration (rawRepeatStep i a) k (NativeLongAsk.numeral 0) z ∧
      NumValue (repeatCode j b k) z := by
    intro k
    induction k with
    | zero=>exact ⟨_,.zero _ (.gen _ _),canonicalNumValue 0⟩
    | succ k ih=>
      obtain ⟨z,hz,hv⟩:=ih
      obtain ⟨u,hu,hr⟩:=rawConsTermRep i a z j b (repeatCode j b k) hi ha ⟨z,.refl _,hv⟩
      exact ⟨u,.succ hz (silentTrans (rawRepeatStepApply i a z hv.1) hu) hr.1,hr⟩
  obtain ⟨z,hz,hv⟩:=iter k
  exact ⟨z,numEliminate hn CN (.lam _ _) (.gen _ _) hz,hv⟩

theorem repeatCodeTermRep (i a n : Tm g Δ Γ CN) (j b k : Nat)
    (hi : NumRep j i.term) (ha : NumRep b a.term) (hn : NumRep k n.term) :
    NumRep (repeatCode j b k) (repeatCodeTerm i a n).term := by
  rw [repeatCodeTermExact]
  exact rawRepeatTermRep _ _ _ _ _ _ hi ha hn

#print axioms rawRepeatTermRep
#print axioms repeatCodeTermRep
end NativeLongAsk.IterativeCollapseTerms
