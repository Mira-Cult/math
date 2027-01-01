import OrdinalAnalysisAdaptersPAClockReflection436.SmallOrdinalRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z

def rankExpr {j:Nat}(m n:PR j):PR j:=two rankPR m n

def eraseSuffixPR : PR 2 :=
  two prefixReceiptPR (.proj 0) (one zeroReceiptPR (.proj 1))
def eraseSuffix (a b:M):M:=at2 eraseSuffixPR a b
theorem eraseSuffixExact (a b:M):eraseSuffix a b=at2 prefixReceiptPR a (zeroReceipt b) := by
  unfold eraseSuffix eraseSuffixPR at2
  rw [twoE,Equations.proj,oneE,Equations.proj];rfl

theorem eraseSuffixInfo (a b k:M)(va:validM a=O)(vb:validM b=O)(vab:validM (appendM a b)=O):
    ReceiptInfo (eraseSuffix a b) (appendM a b) a k := by
  rw [eraseSuffixExact]
  have z:=zeroReceiptInfo b vb
  have z' : ReceiptInfo (zeroReceipt b) b Z k:=⟨z.1,z.2.1,z.2.2.1,z.2.2.2 ▸ leZ _⟩
  have h:=liftPrefixBounded (a:=a) z' vab (by rw [appendRightZero];exact va)
  rwa [appendRightZero] at h

/-- If the ω-coefficients agree, the receipt erases just the
remaining finite suffix, with base zero. -/
def sameReceiptPR : PR 3 :=
  let m:=PR.proj (0:Fin 3)
  let n:=PR.proj (1:Fin 3)
  let v:=PR.proj (2:Fin 3)
  two eraseSuffixPR (rankExpr m (inc v)) (rankExpr .zero (sub n (inc v)))

def sameReceipt (m n v:M):M:=at3 sameReceiptPR m n v
theorem sameReceiptExact (m n v:M):sameReceipt m n v=
    eraseSuffix (rank m (S v)) (rank Z (n⊖ₚS v)) := by
  unfold sameReceipt sameReceiptPR at3 rankExpr
  simp only [twoE,Equations.proj,incE,subE,Equations.zero];rfl

theorem sameReceiptInfo (m n v k:M)(h:v<ₚn):
    ReceiptInfo (sameReceipt m n v) (rank m n) (rank m (S v)) k := by
  rw [sameReceiptExact]
  have eq:appendM (rank m (S v)) (rank Z (n⊖ₚS v))=rank m n:=by
    rw [rankAppendFinite,invSub _ _ h]
  have e:=eraseSuffixInfo (rank m (S v)) (rank Z (n⊖ₚS v)) k
    (rankValid _ _) (rankValid _ _) (by rw [eq];exact rankValid _ _)
  rwa [eq] at e

/-- Erase the remaining high blocks and the old finite tail, then
take one actual fundamental step at ω. The target is exactly the
prescribed finite coefficient v+1, not merely an ordinal bound. -/
def lowerReceiptPR : PR 4 :=
  let m:=PR.proj (0:Fin 4)
  let n:=PR.proj (1:Fin 4)
  let u:=PR.proj (2:Fin 4)
  let v:=PR.proj (3:Fin 4)
  let first:=two eraseSuffixPR (rankExpr (inc u) .zero) (rankExpr (sub m (inc u)) n)
  let second:=two prefixReceiptPR (rankExpr u .zero) (two fundReceiptPR (inc (pair (inc (pair .zero .zero)) .zero)) v)
  two composeReceiptPR first second

def lowerReceipt (m n u v:M):M:=eval lowerReceiptPR (push m (push n (push u (push v Fin.elim0))))

theorem lowerReceiptExact (m n u v:M):lowerReceipt m n u v=
    at2 composeReceiptPR (eraseSuffix (rank (S u) Z) (rank (m⊖ₚS u) n))
      (at2 prefixReceiptPR (rank u Z) (at2 fundReceiptPR (consN oneOrd Z) v)) := by
  unfold lowerReceipt lowerReceiptPR rankExpr
  simp only [twoE,Equations.proj,incE,subE,pairE,Equations.zero]
  rfl

theorem lowerReceiptInfo (m n u v k:M)(h:u<ₚm)(b:v≤ₚk):
    ReceiptInfo (lowerReceipt m n u v) (rank m n) (rank u (S v)) k := by
  rw [lowerReceiptExact]
  have eq:appendM (rank (S u) Z) (rank (m⊖ₚS u) n)=rank m n:=by
    rw [rankAppendOmega,invSub _ _ h]
  have first:=eraseSuffixInfo (rank (S u) Z) (rank (m⊖ₚS u) n) k
    (rankValid _ _) (rankValid _ _) (by rw [eq];exact rankValid _ _)
  rw [eq] at first
  have f:=fundamentalBounded (consN oneOrd Z) v k (singletonValid _ oneOrdinalValid) b
  have fund:fundM (consN oneOrd Z) v=rank Z (S v):=by
    rw [←appendZero oneOrd, fundOmegaSucc,rankZero]
  rw [fund] at f
  have second:=liftPrefixBounded (a:=rank u Z) f
    (by rw [rankOne];exact rankValid _ _)
    (by rw [rankAppendOmega,addZ];exact rankValid _ _)
  rw [rankOne,rankAppendOmega,addZ] at second
  exact composeBounded first second

def receiptPR : PR 4 :=
  eqIf (.proj 0) (.proj 2)
    (three sameReceiptPR (.proj 0) (.proj 1) (.proj 3))
    lowerReceiptPR

def receipt (m n u v:M):M:=eval receiptPR (push m (push n (push u (push v Fin.elim0))))
theorem receiptExact (m n u v:M):receipt m n u v=
    if m=u then sameReceipt m n v else lowerReceipt m n u v := by
  unfold receipt receiptPR
  simp only [eqIfE',Equations.proj,Aperture.PRA.Packed.Parametric.threeEActual]
  rfl

theorem receiptInfo (m n u v k:M)
    (h:u<ₚm∨u=m∧v<ₚn)(bound:u<ₚm→v≤ₚk):
    ReceiptInfo (receipt m n u v) (rank m n) (rank u (S v)) k := by
  rw [receiptExact]
  rcases h with h|⟨e,h⟩
  · rw [ite_eq_right (Ne.symm (ltNe h))]
    exact lowerReceiptInfo _ _ _ _ _ h (bound h)
  · subst u
    rw [ite_eq_left rfl]
    exact sameReceiptInfo _ _ _ _ h

#print axioms receiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
