import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackage
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentationStability
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericUtilitiesSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics (NumRep)
open NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem silentRed {a b : Term} (h : Silent a b) : Red a b := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .next h.inside ih

def nodeBank (b : Tm g Δ Γ CN) (w : Tm g Δ Γ W) : Tm g Δ Γ (.arr CN W) :=
  Tm.lam (cnGraded _ _) (chooseNumeral (numericEqualZero (b.weak CN) (Tm.var 0 rfl (cnGraded _ _)))
    (w.weak CN) zeroW (WG _ _))
def nodeInject (b : Tm g Δ Γ CN) (w : Tm g Δ Γ W) : Tm g Δ Γ PL := plPair (nodeBank b w) lZero

def nodeCallback (b : Tm g Δ Γ CN) (h : Tm g Δ Γ (.arr PL L)) : Tm g Δ Γ (.arr W L) :=
  Tm.lam (WG _ _) ((h.weak W).app (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))))

theorem nodeHighTerm (b : Tm g Δ Γ CN) (h : Tm g Δ Γ (.arr PL L)) :
    (nodeHigh b h).term=(lHigh b (nodeCallback b h)).term := rfl


theorem plPairTerm (x : Tm g Δ Γ (.arr CN W)) (y : Tm g Δ Γ L) :
    (plPair x y).term=rawRecord [.arr CN W,L] [x.term,y.term] := rawRecordTerm _ _

theorem numericEqualZeroTerm (b k : Tm g Δ Γ CN) : (numericEqualZero b k).term = rawEqZero b.term k.term := by
  simp only [numericEqualZero,rawEqZero,NativeLongAsk.ParametricPR.Typed.compileTerm,Tm.lam,NativeLongAsk.ParametricPR.Typed.cnTerm]
  rfl

theorem nodeBankTerm (b : Tm g Δ Γ CN) (w : Tm g Δ Γ W) :
    (nodeBank b w).term=.lam CN (rawChooseLazy W (rawEqZero (b.term.ren (·+1)) (.var 0))
      (w.term.ren (·+1)) (zeroW (g:=g) (Δ:=Δ) (Γ:=CN::Γ)).term) := by
  simp only [nodeBank,Tm.lam,chooseNumeral,chooseLazyTerm,numericEqualZeroTerm,Tm.var,Tm.weak,Tm.rename]

theorem nodeBankApply (b : Tm g [] [] CN) (w : Tm g [] [] W) (k : Tm g [] [] CN)
    (n : Nat) (hb : NumRep n b.term) (hk : NumRep n k.term) : PureConv ((nodeBank b w).app k).term w.term := by
  apply Red.pureConv _ ((nodeBank b w).app k).pure
  change Red (.app (nodeBank b w).term k.term) w.term
  rw [nodeBankTerm]
  refine (beta _ _ _).trans ?_
  unfold Term.plug
  rw [rawChooseSub,rawEqZeroSub]
  simp only [Term.sub,termSubRen,termSubId]
  have r := numericEqualZeroRep b k n n hb hk
  simp only [ite_true] at r
  rw [numericEqualZeroTerm] at r
  have h:=rawChooseLazyRun W (rawEqZero b.term k.term) w.term
    ((zeroW (g:=g) (Δ:=[]) (Γ:=[CN])).term.plug k.term) r
  simp only [ite_true] at h
  exact silentRed h


/-- Actual closed substitution, preserving the native typing derivation
and purity, with no context-dependent assumption about closed defaults. -/
def plugClosed {A B : Ty} (t : Tm g [] [A] B) (x : Tm g [] [] A) : Tm g [] [] B := by
  refine ⟨t.term.plug x.term, t.typed.sub (pop x.term) ?_, pureSub t.pure (pop x.term) ?_⟩
  · intro i a hi
    cases i with
    | zero => change some A=some a at hi; cases hi; exact x.typed
    | succ i => simp at hi
  · intro i; cases i with
    | zero => exact x.pure
    | succ i => exact .var _

def substitutedBank (b : Tm g [] [] CN) (w : Tm g [] [] W) : Tm g [] [] (.arr CN W) :=
  plugClosed (nodeBank (b.weak W) (Tm.var 0 rfl (WG _ _))) w

def substitutedInject (b : Tm g [] [] CN) (w : Tm g [] [] W) : Tm g [] [] PL :=
  plugClosed (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))) w

theorem substitutedInjectPair (b : Tm g [] [] CN) (w : Tm g [] [] W) :
    (substitutedInject b w).term = (plPair (substitutedBank b w) (plugClosed lZero w)).term := by
  change (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))).term.plug w.term = _
  rw [nodeInject,plPairTerm,plPairTerm]
  unfold Term.plug
  rw [rawRecordSub]
  rfl

theorem nodeCallbackBeta (b : Tm g [] [] CN) (h : Tm g [] [] (.arr PL L)) (w : Tm g [] [] W) :
    Red ((nodeCallback b h).app w).term (h.app (substitutedInject b w)).term := by
  refine (beta W _ _).trans ?_
  change Red ((Term.app (h.term.ren (·+1)) (nodeInject (b.weak W) (Tm.var 0 rfl (WG _ _))).term).plug w.term) _
  unfold Term.plug
  simp only [Term.sub,termSubRen,termSubId]
  exact .refl _

theorem substitutedBankApply (b : Tm g [] [] CN) (w : Tm g [] [] W) (k : Tm g [] [] CN)
    (n : Nat) (hb : NumRep n b.term) (hk : NumRep n k.term) : PureConv ((substitutedBank b w).app k).term w.term := by
  apply Red.pureConv _ ((substitutedBank b w).app k).pure
  change Red (.app ((nodeBank (b.weak W) (Tm.var 0 rfl (WG _ _))).term.plug w.term) k.term) w.term
  rw [nodeBankTerm]
  unfold Term.plug
  simp only [Term.sub,rawChooseSub,rawEqZeroSub,Tm.weak,Tm.rename,Tm.var,termSubLift]
  simp only [termSubRen,termSubId,Term.upSub]
  refine (beta _ _ _).trans ?_
  unfold Term.plug
  rw [rawChooseSub,rawEqZeroSub]
  simp only [Term.sub,termSubRen,termSubId]
  have r := numericEqualZeroRep b k n n hb hk
  simp only [ite_true] at r
  rw [numericEqualZeroTerm] at r
  exact silentRed (by simpa only [ite_true] using rawChooseLazyRun W (rawEqZero b.term k.term) w.term _ r)

#print axioms nodeBankApply
#print axioms substitutedBankApply
#print axioms nodeCallbackBeta
end NativeLongAsk.IterativeCollapseTerms
