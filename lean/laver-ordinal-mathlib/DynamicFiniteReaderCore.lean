import FiniteRankMajorant
import NativeFiniteReaderRank
import NativeSelectedSemantics
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace NativeQuery.DynamicFiniteReader
open NativeLongAsk NativeLazyReceipt Aperture.Bridge
open NativeQuery.NativeSelectedSemantics NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.AddressedTypeTranslation NativeQuery.NativePrimitiveRecursion
open NativeLongAsk.FinitePlan.Numeric

def Th : Ty := .arr CN CN

def repeatStep : Term :=
  .lam Th (rawThunk (.ask (rawThunk (.app (.var 0) (NativeLongAsk.numeral 0)))))

def quietBody : Nat→Term
  | 0=>NativeLongAsk.numeral 0
  | n+1=>.ask (rawThunk (.app (rawThunk (quietBody n)) (NativeLongAsk.numeral 0)))

theorem stepApply (n : Nat) :
    Silent (.app repeatStep (rawThunk (quietBody n))) (rawThunk (quietBody (n+1))) := by
  have vv : Value (rawThunk (quietBody n)) := .lam _ _
  have h := silentBeta Th (rawThunk (.ask (rawThunk (.app (.var 0) (NativeLongAsk.numeral 0))))) vv
  have e : Silent (.app repeatStep (rawThunk (quietBody n)))
      (rawThunk (.ask (rawThunk (.app (rawThunk (quietBody n)) (NativeLongAsk.numeral 0))))) := by
    simpa only [repeatStep,Term.plug,rawThunkSub,Term.sub,canonicalNumeralSub] using h
  exact e

theorem iterationRepeat (n : Nat) :
    ValueIteration repeatStep n (rawThunk (NativeLongAsk.numeral 0)) (rawThunk (quietBody n)) := by
  induction n with
  | zero=>exact .zero _ (.lam _ _)
  | succ n ih=>exact .succ ih (stepApply n) (.lam _ _)

def repeatRaw (count : Term) : Term :=
  .app (.app (.app (.spec count Th) repeatStep) (rawThunk (NativeLongAsk.numeral 0))) (NativeLongAsk.numeral 0)

theorem repeatRawRun {count : Term} {n : Nat} (h:NumRep n count) :
    Silent (repeatRaw count) (quietBody n) := by
  obtain ⟨v,hv,hn⟩:=h
  have he := hn.2 Th repeatStep (rawThunk (NativeLongAsk.numeral 0)) (rawThunk (quietBody n))
    (.lam _ _) (.lam _ _) (iterationRepeat n)
  exact silentTrans (silentAppL (silentTrans
    (silentAppL (silentAppL (silentSpec hv Th) repeatStep) _) he) _)
    (rawThunkApply (.gen _ _))

theorem repeatQuiet (n : Nat) : ∀ u,¬Selected (quietBody n) none u := by
  cases n with
  | zero=>intro u h;cases h
  | succ n=>intro u h;cases h with | ask h=>cases h

theorem repeatReply (n r : Nat) :
    ∃ u,Selected (quietBody (n+1)) (some r) u ∧ Silent u (quietBody n) := by
  refine ⟨_,.reply r (.lam _ _),?_⟩
  exact silentTrans (rawThunkApply (.gen _ _)) (rawThunkApply (.gen _ _))

def readerCount (p : PR 2) (c : Nat) : Term :=
  rawPR p (Fin.cases (NativeLongAsk.numeral c) (Fin.cases (.var 0) Fin.elim0))
def readerRaw (p : PR 2) (c : Nat) : Term := .ask (.lam CN (repeatRaw (readerCount p c)))

theorem repeatStepSub (σ : Nat→Term) : repeatStep.sub σ=repeatStep := by
  simp [repeatStep,Term.sub,rawThunkSub,Term.upSub,canonicalNumeralSub]
theorem repeatRawSub (t : Term) (σ : Nat→Term) :
    (repeatRaw t).sub σ=repeatRaw (t.sub σ) := by
  simp [repeatRaw,Term.sub,repeatStepSub,rawThunkSub,canonicalNumeralSub]

theorem readerReply (p : PR 2) (c r : Nat) :
    ∃ u,Selected (readerRaw p c) (some r) u ∧ Silent u (quietBody (test p c r)) := by
  refine ⟨_,.reply r (.lam _ _),?_⟩
  have he := silentBeta CN (repeatRaw (readerCount p c)) (Value.gen _ _ : Value (NativeLongAsk.numeral r))
  apply silentTrans he
  unfold Term.plug
  rw [repeatRawSub,readerCount,rawPRSub]
  apply repeatRawRun
  apply rawPRRep
  intro i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · change NumRep c ((NativeLongAsk.numeral c).sub _)
    rw [canonicalNumeralSub]
    exact canonicalNumRep c
  · exact canonicalNumRep r


def stepT {Γ : List Ty} : Tm 0 [] Γ (.arr Th Th) :=
  Tm.lam (.arr (cnKind _ _) (cnKind _ _))
    (Tm.lam (cnKind _ _) (Tm.ask (Tm.lam (cnKind _ _)
      (Tm.app (Tm.var 2 rfl) (numeral 0)))))

def zeroT {Γ : List Ty} : Tm 0 [] Γ Th :=
  Tm.lam (cnKind _ _) (numeral 0)

theorem stepTTerm (Γ : List Ty) : (stepT (Γ:=Γ)).term=repeatStep := by rfl
theorem zeroTTerm (Γ : List Ty) : (zeroT (Γ:=Γ)).term=rawThunk (NativeLongAsk.numeral 0) := by rfl

def readerT (p : PR 2) (c : Nat) : Tm 0 [] [] CN :=
  Tm.ask (Tm.lam (cnKind _ _)
    (Tm.app (iterate
      (compilePR p (Fin.cases (numeral c) (Fin.cases (Tm.var 0 rfl) Fin.elim0)))
      (.arr (cnKind _ _) (cnKind _ _)) stepT zeroT) (numeral 0)))

theorem readerTTerm (p : PR 2) (c : Nat) : (readerT p c).term=readerRaw p c := by
  simp only [readerT,readerRaw,Tm.ask,Tm.lam,Tm.app,iterate,Tm.spec,stepTTerm,zeroTTerm,numeralBuilderTerm,
    repeatRaw,readerCount,compilePRTerm]
  congr 7
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · exact numeralBuilderTerm c
  · rfl

theorem readerTyped (p : PR 2) (c : Nat) :
    RawTypedFwd 2 (fun _=>0) [] (readerRaw p c) CN ∧ tmScoped 0 0 (readerRaw p c) := by
  rw [←readerTTerm]
  exact NativeQuery.NativeReaderClosedness.closedFromFinite (readerT p c).typed

open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeLazyReceipt.Semantic
open NativeQuery.NativeSourceReceiptExact
open Ordinal

noncomputable def readerState (p : PR 2) (c : Nat) : State :=
  ⟨readerRaw p c,typedAcc (by omega : 2≤2) _ _ (readerTyped p c).1 (readerTyped p c).2,
    by rintro ⟨u,h⟩;cases h with | ask h=>cases h⟩

theorem readerState_val (p : PR 2) (c : Nat) : (readerState p c).val=readerRaw p c:=rfl
attribute [local irreducible] sourceOrdinalRank readerState

theorem quietBodyRank (q : State) (n : Nat) (e:q.val=quietBody n) :
    sourceOrdinalRank source q=(n:Ordinal.{0}) := by
  induction n generalizing q with
  | zero =>
    have a : active q=false := by
      cases h:active q with
      | false=>rfl
      | true=>obtain ⟨u,hu⟩:=(activeIff q 0).mp h
              rw [e] at hu
              cases hu
    rw [(sourceOrdinalSpec source).1 _ a]
    rfl
  | succ n ih =>
    have a : active q=true := by
      obtain ⟨u,hu,_⟩:=repeatReply n 0
      rw [←e] at hu
      exact (activeIff q 0).mpr ⟨u,hu⟩
    have em (r : Nat) : (queryAt q r).val=quietBody n := by
      obtain ⟨u,hu,hv⟩:=repeatReply n r
      rw [←e] at hu
      exact macroUnique (queryAtMacro q r a) ⟨u,hu,hv⟩ (queryAt q r).property.2
        (by rintro ⟨v,h⟩;exact repeatQuiet n v h)
    have ep (i : Nat) : source.next q i=queryAt q 0 :=
      Subtype.ext (show (queryAt q (diagPair i).1).val=(queryAt q 0).val from (em _).trans (em 0).symm)
    rw [NativeQuery.NativeFiniteReader.constantNextRank q (queryAt q 0) a ep,ih _ (em 0),Nat.cast_succ]


#print axioms quietBodyRank
#print axioms readerTyped
end NativeQuery.DynamicFiniteReader
