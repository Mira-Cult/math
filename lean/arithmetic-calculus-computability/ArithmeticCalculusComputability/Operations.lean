import ArithmeticCalculusComputability.CanonicalCoding
import ArithmeticCodingMathlib.SyntaxPR
import ArithmeticCodingMathlib.SerialPRFold


/-! Exact primitive-recursive inference for every original Stock
context, including open contexts. -/
namespace Aperture.ComputabilityBridge.CanonicalStockCoding
open Z3Source DescentReview
open Aperture.Bridge Aperture.Code Aperture.Batch
open Aperture.Graded.PrimitiveDescent.Walk
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

def inferRaw : PR 1 := DescentReview.Q.inferAt (left arg) (right arg)

theorem contextPrim : Primrec DescentReview.Q.context :=
  pairPrim.comp Primrec.list_length packPrim

theorem inferRawPrim : Primrec₂ (fun c p=>unary inferRaw (Aperture.Batch.encode c p)) := by
  have h : Primrec (unary inferRaw) := (unaryPrim inferRaw).of_eq fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i
  exact h.comp pairPrim

theorem inferRawExact (c : Ctx) (p : Pf) :
    unary inferRaw (Aperture.Batch.encode (DescentReview.Q.context c) (proof p))=Encodable.encode (infer c p) := by
  unfold inferRaw
  rw [DescentReview.Q.inferAt_ok (k:=c) (p:=p) (by simp only [clock_code]) (by simp only [clock_code])]
  cases infer c p <;> rfl

theorem inferPrim : Primrec₂ infer := by
  apply Primrec₂.encode_iff.mp
  exact Primrec₂.mk <| (inferRawPrim.comp (contextPrim.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>inferRawExact a.1 a.2

#print axioms inferRawExact
#print axioms inferPrim
end Aperture.ComputabilityBridge.CanonicalStockCoding


/-! Computational source calculus: actual Stock context extension,
formula substitution, lifting and well-formedness, via the published
literal numerical programs. -/
namespace Aperture.ComputabilityBridge.CanonicalStockCoding
open Z3Source DescentReview
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

@[instance_reducible] def sortEncoding : Encodable SortTy where
  encode := SortTy.level
  decode n := some (SortTy.ofLevel n)
  encodek s := congrArg some (Read.sort_ok s)
scoped instance sortPrimcodable : Primcodable SortTy where
  toEncodable := sortEncoding
  prim := Nat.Primrec.succ.of_eq fun n=>by
    change n+1=(SortTy.ofLevel n).level+1
    rw [SortTy.level_ofLevel]
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

private theorem rawUnaryPrim (p : PR 1) : Primrec (unary p) :=
  (unaryPrim p).of_eq fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i

def liftRaw : PR 1 := DescentReview.Q.lift (left arg) (left (right arg)) (right (right arg))
def substRaw : PR 1 := DescentReview.Q.subst (left arg) (left (right arg)) (left (right (right arg))) (right (right (right arg)))
def wellFormedRaw : PR 1 := DescentReview.Q.wf (left arg) (right arg)
def pushRaw : PR 1 := DescentReview.Q.push (left arg) (right arg)

private theorem liftRawExact (s : SortTy) (k : Nat) (a : Fm) :
    unary liftRaw (Aperture.Batch.encode s.level (Aperture.Batch.encode k (form a)))=form (a.lift s k) := by
  unfold liftRaw
  exact DescentReview.Q.lift_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
private theorem substRawExact (s : SortTy) (k : Nat) (u : Tm) (a : Fm) :
    unary substRaw (Aperture.Batch.encode s.level (Aperture.Batch.encode k (Aperture.Batch.encode (term u) (form a))))=form (a.subst s k u) := by
  unfold substRaw
  exact DescentReview.Q.subst_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])

theorem liftPrim : Primrec (fun p : SortTy×Nat×Fm=>p.2.2.lift p.1 p.2.1) := by
  apply Primrec.encode_iff.mp
  exact ((rawUnaryPrim liftRaw).comp (pairPrim.comp (Primrec.encode.comp Primrec.fst)
    (pairPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))).of_eq
      fun p=>liftRawExact p.1 p.2.1 p.2.2

theorem substPrim : Primrec (fun p : SortTy×Nat×Tm×Fm=>p.2.2.2.subst p.1 p.2.1 p.2.2.1) := by
  apply Primrec.encode_iff.mp
  exact ((rawUnaryPrim substRaw).comp (pairPrim.comp (Primrec.encode.comp Primrec.fst)
    (pairPrim.comp (Primrec.fst.comp Primrec.snd) (pairPrim.comp
      (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).of_eq
      fun p=>substRawExact p.1 p.2.1 p.2.2.1 p.2.2.2

theorem wellFormedPrim : Primrec₂ (fun c : Ctx=>fun a : Fm=>a.wf c) := by
  have H : Primrec (fun p : Ctx×Fm=>unary wellFormedRaw (Aperture.Batch.encode (DescentReview.Q.context p.1) (form p.2))) :=
    (rawUnaryPrim wellFormedRaw).comp (pairPrim.comp (contextPrim.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))
  exact Primrec₂.mk ((Primrec.beq.comp H (Primrec.const 1)).of_eq fun p=>by
    have e : unary wellFormedRaw (Aperture.Batch.encode (DescentReview.Q.context p.1) (form p.2))=bit (p.2.wf p.1) := by
      unfold wellFormedRaw
      exact DescentReview.Q.wf_ok (by simp only [clock_code]) (by simp only [clock_code])
    rw [e]; cases p.2.wf p.1 <;> rfl)

theorem pushPrim : Primrec₂ Ctx.push := by
  have H : Primrec (fun p : Ctx×SortTy=>unary pushRaw (Aperture.Batch.encode (DescentReview.Q.context p.1) p.2.level)) :=
    (rawUnaryPrim pushRaw).comp (pairPrim.comp (contextPrim.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))
  exact Primrec₂.mk ((unpackPrim.comp (secondPrim.comp H)).of_eq fun p=>by
    have e : unary pushRaw (Aperture.Batch.encode (DescentReview.Q.context p.1) p.2.level)=DescentReview.Q.context (p.1.push p.2) := by
      unfold pushRaw
      exact DescentReview.Q.push_ok (by simp only [clock_code]) (by simp only [clock_code])
    change unpack (decode (unary pushRaw (Aperture.Batch.encode (DescentReview.Q.context p.1) p.2.level))).2=p.1.push p.2
    rw [e,DescentReview.Q.context,decoded,unpack_pack])

#print axioms liftPrim
#print axioms substPrim
#print axioms wellFormedPrim
#print axioms pushPrim
end Aperture.ComputabilityBridge.CanonicalStockCoding

