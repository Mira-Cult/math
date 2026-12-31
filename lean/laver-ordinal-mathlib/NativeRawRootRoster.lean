import NativeRawCertificate
import NativeHistoricalTypedUpper
import NativeSourceReceiptExact

/-! Finite typed certificates and actual accepted source receipts enumerate
all independently typed quiet roots. The proof checker does not decide
normalization or arbitrary termination; it checks concrete finite data. -/
namespace NativeQuery.NativeRawRootRoster
open NativeLongAsk NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.HistoricalQuietGraph NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.NativeRawCertificate NativeQuery.NativeSourceReceiptExact
open Aperture.Bridge Aperture.Code

def scopeTy (d : Nat) : Ty→Bool
  | .var i=>decide (i<d)
  | .arr a b | .app a b=>scopeTy d a && scopeTy d b
  | .all _ b | .lam _ b=>scopeTy (d+1) b

def scopeTm (d e : Nat) : Term→Bool
  | .var i=>decide (i<d)
  | .lam a b=>scopeTy e a && scopeTm (d+1) e b
  | .app a b=>scopeTm d e a && scopeTm d e b
  | .gen _ b=>scopeTm d (e+1) b
  | .spec f a=>scopeTm d e f && scopeTy e a
  | .ask f=>scopeTm d e f

theorem scopeTyExact (d : Nat) (a : Ty) : scopeTy d a=true ↔ tyScoped d a := by
  induction a generalizing d <;> simp_all [scopeTy,tyScoped]
theorem scopeTmExact (d e : Nat) (t : Term) : scopeTm d e t=true ↔ tmScoped d e t := by
  induction t generalizing d e <;> simp_all [scopeTm,tmScoped,scopeTyExact]

def traceCheck (t : Term) : List SourceReceipt→Option Term
  | []=>some t
  | r::rs=>if r.before=t ∧ r.ok=true then traceCheck r.after rs else none

theorem traceSound {t u : Term} {p : List SourceReceipt} (h : traceCheck t p=some u) :
    LiteralSourceTrace (tCode t) (tCode u) ∧
    (Acc NativeQuery.RawSourceAccessibility.StepRel t→Acc NativeQuery.RawSourceAccessibility.StepRel u) := by
  induction p generalizing t with
  | nil=>cases Option.some.inj h; exact ⟨.nil _,id⟩
  | cons r rs ih=>
    simp only [traceCheck] at h
    split at h
    · rename_i hR
      have hs := r.sound hR.2
      obtain ⟨ht,ha⟩ := ih h
      rw [hR.1] at hs
      exact ⟨.step (receiptComplete hs) ht,fun acc=>ha (acc.inv ⟨r.label,hs⟩)⟩
    · contradiction

theorem literalReceipt {t : Term} {u : Nat} (h : LiteralSourceStep (tCode t) u) :
    ∃ r : SourceReceipt, r.before=t ∧ tCode r.after=u ∧ r.ok=true := by
  obtain ⟨c,hc,hr,ht,hu⟩:=h
  open NativeLongAsk.ReceiptProofPlan.Numeric in
  have hc' := (actualSyntaxFlagExact .source c).mp (by rwa [flagSourceEq])
  have hc'' : (ReceiptProofPlan.Numeric.decSource (ReceiptProofPlan.Numeric.treeDecode c)).isSome=true := hc'
  cases e : ReceiptProofPlan.Numeric.decSource (ReceiptProofPlan.Numeric.treeDecode c) with
  | none=>simp [e] at hc''
  | some r=>
    have he : ReceiptProofPlan.Numeric.sourceCode r=c := by
      unfold ReceiptProofPlan.Numeric.sourceCode
      rw [ReceiptProofPlan.Numeric.encSource_of_dec e,ReceiptProofPlan.Numeric.treeDecode_inverse]
    rw [←he,←sourcePrEq,ReceiptProofPlan.Numeric.actualSourceExact] at hr
    have ok : r.ok=true := by simpa [ReceiptProofPlan.Numeric.bCode] using hr
    have f := ReceiptProofPlan.Numeric.sourceReceiptFields r
    rw [←he,←leftEq'] at ht
    change ReceiptProofPlan.Numeric.rawL (ReceiptProofPlan.Numeric.sourceCode r)=_ at ht
    rw [f.1] at ht
    change ReceiptProofPlan.Numeric.tCode r.before=_ at ht
    rw [termCodeEq] at ht
    rw [←he,←leftEq',←rightEq'] at hu
    change ReceiptProofPlan.Numeric.rawL (ReceiptProofPlan.Numeric.rawR (ReceiptProofPlan.Numeric.sourceCode r))=_ at hu
    rw [f.2.1] at hu
    change ReceiptProofPlan.Numeric.tCode r.after=_ at hu
    rw [termCodeEq] at hu
    have eq : r.before=t := (ReceiptProofPlan.Numeric.tCode_eq_iff _ _).mp (by rw [termCodeEq,termCodeEq];exact ht)
    exact ⟨r,eq,hu,ok⟩

theorem traceCompleteCode {a b : Nat} (h : LiteralSourceTrace a b) :
    ∀ t : Term, tCode t=a → ∃ p u, traceCheck t p=some u ∧ tCode u=b := by
  induction h with
  | nil q=>exact fun t ht=>⟨[],t,rfl,ht⟩
  | step h hs ih=>
    intro t ht
    rw [←ht] at h
    obtain ⟨r,hbefore,ha,ok⟩ := literalReceipt h
    obtain ⟨p,u,hp,hu⟩ := ih r.after ha
    exact ⟨r::p,u,by simp [traceCheck,hbefore,ok,hp],hu⟩

def rootCheck (g : Nat) (p : Certificate) (trace : List SourceReceipt) : Option Nat := do
  let (t,_a) ← check (g+2) (fun _=>0) [] p
  if scopeTm 0 0 t then
    let u ← traceCheck t trace
    if unary HistoricalCodec.quietPR (tCode u)=1 then some (tCode u) else none
  else none

theorem rootCheckSound {g c : Nat} {p : Certificate} {trace : List SourceReceipt}
    (h : rootCheck g p trace=some c) :
    ∃ q : State, GradeRoot (g+2) q ∧ stateCode q=c := by
  cases e : check (g+2) (fun _=>0) [] p with
  | none=>simp [rootCheck,e] at h
  | some r=>
    obtain ⟨t,a⟩:=r
    simp only [rootCheck,e] at h
    dsimp at h
    split at h
    · rename_i hs
      cases he : traceCheck t trace with
      | none=>simp [he] at h
      | some u=>
        simp [he] at h
        obtain ⟨hq,rfl⟩:=h
        have ht := checkSound e
        have sc := (scopeTmExact _ _ _).mp hs
        obtain ⟨tr,acc⟩:=traceSound he
        let q : State := ⟨u,acc (typedAcc (by omega) t a ht sc),
          (HistoricalCodec.ModeProof.historicalQuietIff u).mp hq⟩
        exact ⟨q,⟨t,a,ht,sc,tr⟩,rfl⟩
    · contradiction

theorem rootCheckComplete {g : Nat} (q : State) (h : GradeRoot (g+2) q) :
    ∃ p trace, rootCheck g p trace=some (stateCode q) := by
  obtain ⟨t,a,ht,hs,htrace⟩:=h
  obtain ⟨p,hp⟩:=checkComplete ht
  obtain ⟨trace,u,htr,hu⟩:=traceCompleteCode htrace t rfl
  have eq : u=q.val := (ReceiptProofPlan.Numeric.tCode_eq_iff _ _).mp
    (by rw [termCodeEq,termCodeEq]; exact hu)
  subst u
  exact ⟨p,trace,by simp [rootCheck,hp,(scopeTmExact _ _ _).mpr hs,htr,quietNumeric q,stateCode]⟩

#print axioms scopeTmExact
#print axioms traceSound
#print axioms literalReceipt
#print axioms traceCompleteCode
#print axioms rootCheckSound
#print axioms rootCheckComplete
end NativeQuery.NativeRawRootRoster
