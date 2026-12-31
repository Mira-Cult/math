import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinProduct

/-! The actual Cantor pairing graph and its polynomial equation agree
in every PRA model, not merely on standard numerical codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed
open Bridge Code Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type}[Ops M][Model M]

theorem doubleAdd (a b:M): (a⊕ₚb)⊕ₚ(a⊕ₚb)=(a⊕ₚa)⊕ₚ(b⊕ₚb):=by
  rw [addAssoc,←addAssoc b a b,addComm b a,addAssoc,←addAssoc]

theorem twiceTriModel (n:M):tri n⊕ₚtri n=timesM n (S n):=by
  refine Model.induction (fun i=>tri i⊕ₚtri i=timesM i (S i)) (by unfold tri timesM;pra_matrix) ?_ ?_ n
  · rw [triZ,addZ,timesMZero]
  · intro i ih
    rw [triS,addSucc,addS,doubleAdd,ih,timesMSucc,timesMSuccRight,addS,addS,addAssoc,timesMSuccRight,timesMSuccRight,addAssoc,addAssoc]

theorem doubleCancel (a b:M)(h:a⊕ₚa=b⊕ₚb):a=b:=by
  rcases leOrLt a b with le|gt
  · rcases ltOrEq le with lt|eq
    · have p:a⊕ₚa<ₚb⊕ₚb:=by
        change S (a⊕ₚa)≤ₚb⊕ₚb
        rw [←addSucc]
        exact leTrans (leAddRight lt a) (leAddLeft b le)
      rw [h] at p;exact False.elim (notLT _ p)
    · exact eq
  · have p:b⊕ₚb<ₚa⊕ₚa:=by
      change S (b⊕ₚb)≤ₚa⊕ₚa
      rw [←addSucc]
      exact leTrans (leAddRight gt b) (leAddLeft a (leTrans (leStep _) gt))
    rw [←h] at p;exact False.elim (notLT _ p)

theorem pairPolynomial (a b z:M):
    pairN a b=z↔z⊕ₚz=timesM (a⊕ₚb) (S (a⊕ₚb))⊕ₚ(b⊕ₚb):=by
  have poly:pairN a b⊕ₚpairN a b=timesM (a⊕ₚb) (S (a⊕ₚb))⊕ₚ(b⊕ₚb):=by
    unfold pairN
    rw [doubleAdd,twiceTriModel]
  exact ⟨fun e=>e ▸ poly,fun e=>doubleCancel _ _ (poly.trans e.symm)⟩

#print axioms pairPolynomial
end Aperture.PRA.Packed
