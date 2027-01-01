import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankReceipt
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

def triple (n:M):M:=n⊕ₚn⊕ₚn
def triplePR {j:Nat}(n:PR j):PR j:=add (add n n) n
theorem tripleExact {j:Nat}(n:PR j)(args:Fin j→M):eval (triplePR n) args=triple (eval n args):=by
  unfold triplePR triple
  simp only [addE]

theorem tripleSucc (n:M):triple (S n)=S (S (S (triple n))) := by
  unfold triple
  simp only [addS,addSucc]

theorem tripleMono {u v:M}(h:u≤ₚv):triple u≤ₚtriple v := by
  unfold triple
  have d:u⊕ₚu≤ₚv⊕ₚv:=leTrans (leAddRight h u) (leAddLeft v h)
  exact leTrans (leAddRight d u) (leAddLeft (v⊕ₚv) h)

theorem tripleRoom {v n:M}(h:v<ₚn): S (triple v)<ₚtriple n := by
  have e:=tripleMono h
  change triple (S v)≤ₚtriple n at e
  rw [tripleSucc] at e
  exact leTrans (leStep _) e

def scaledRankPR :PR 2:=rankExpr (.proj 0) (triplePR (.proj 1))
def scaledRank (m n:M):M:=at2 scaledRankPR m n
theorem scaledRankExact (m n:M):scaledRank m n=rank m (triple n) := by
  unfold scaledRank scaledRankPR rankExpr at2
  rw [twoE,Equations.proj,tripleExact,Equations.proj];rfl

def intermediate (m n:M):M:=rank m (S (triple n))
def intermediatePR :PR 2:=rankExpr (.proj 0) (inc (triplePR (.proj 1)))
theorem intermediateExact (m n:M):at2 intermediatePR m n=intermediate m n := by
  unfold intermediatePR intermediate rankExpr at2
  rw [twoE,Equations.proj,incE,tripleExact,Equations.proj];rfl

def regularReceiptPR :PR 4 :=
  .comp receiptPR (fun i=>if i=1 then triplePR (.proj 1) else if i=3 then triplePR (.proj 3) else .proj i)
def splitFirstPR :PR 4 :=
  .comp receiptPR (fun i=>if i=1 then triplePR (.proj 1) else if i=3 then inc (triplePR (.proj 3)) else .proj i)
def splitSecondPR :PR 2:=one identityPR intermediatePR

def at4 (p:PR 4)(m n u v:M):M:=eval p (push m (push n (push u (push v Fin.elim0))))
theorem regularExact (m n u v:M):at4 regularReceiptPR m n u v=receipt m (triple n) u (triple v) := by
  unfold at4 regularReceiptPR receipt
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>Fin.elim0 j) i) i) i) i
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),Equations.proj];rfl
  · rw [ite_eq_left (by decide),tripleExact,Equations.proj];rfl
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),Equations.proj];rfl
  · rw [ite_eq_right (by decide),ite_eq_left (by decide),tripleExact,Equations.proj];rfl

theorem splitFirstExact (m n u v:M):at4 splitFirstPR m n u v=receipt m (triple n) u (S (triple v)) := by
  unfold at4 splitFirstPR receipt
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>Fin.elim0 j) i) i) i) i
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),Equations.proj];rfl
  · rw [ite_eq_left (by decide),tripleExact,Equations.proj];rfl
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),Equations.proj];rfl
  · rw [ite_eq_right (by decide),ite_eq_left (by decide),incE,tripleExact,Equations.proj];rfl

theorem splitSecondExact (m n:M):at2 splitSecondPR m n=identityReceipt (intermediate m n) := by
  unfold splitSecondPR at2
  rw [oneE];change identityReceipt (at2 intermediatePR m n)=_
  rw [intermediateExact]

theorem regularInfo (m n u v k:M)(h:u<ₚm∨u=m∧v<ₚn)
    (b:u<ₚm→triple v≤ₚk):
    ReceiptInfo (at4 regularReceiptPR m n u v) (scaledRank m n)
      (appendM (scaledRank u v) oneOrd) k := by
  rw [regularExact,scaledRankExact,scaledRankExact,rankFiniteSucc]
  apply receiptInfo _ _ _ _ _ ?_ b
  rcases h with h|⟨e,h⟩
  · exact .inl h
  · exact .inr ⟨e,leTrans (leStep _) (tripleRoom h)⟩

theorem splitFirstInfo (m n u v k:M)(h:u<ₚm∨u=m∧v<ₚn)
    (b:u<ₚm→S (triple v)≤ₚk):
    ReceiptInfo (at4 splitFirstPR m n u v) (scaledRank m n)
      (appendM (intermediate u v) oneOrd) k := by
  rw [splitFirstExact,scaledRankExact,intermediate,rankFiniteSucc]
  apply receiptInfo _ _ _ _ _ ?_ b
  rcases h with h|⟨e,h⟩
  · exact .inl h
  · exact .inr ⟨e,tripleRoom h⟩

theorem splitSecondInfo (u v k:M):
    ReceiptInfo (at2 splitSecondPR u v) (intermediate u v) (appendM (scaledRank u v) oneOrd) k := by
  rw [splitSecondExact,scaledRankExact,rankFiniteSucc]
  change ReceiptInfo (identityReceipt (intermediate u v)) (intermediate u v) (intermediate u v) k
  have z:=identityInfo (intermediate u v) (rankValid _ _)
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2 ▸ leZ _⟩

#print axioms regularInfo
#print axioms splitFirstInfo
#print axioms splitSecondInfo
end Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
