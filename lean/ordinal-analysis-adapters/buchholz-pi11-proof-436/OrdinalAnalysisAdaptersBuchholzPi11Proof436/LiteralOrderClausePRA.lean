import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralEqualityReady
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open Aperture.PRA.Object (Tm Fm)
attribute [local instance] Classical.propDecidable

theorem ltBitModel {n : Nat} {M : Type} [Ops M] [Model M] (f g : PR n) (xs : Fin n→M) :
    eval (ltBit f g) xs=Aperture.PRA.O ↔ eval f xs<ₚ eval g xs := by
  unfold ltBit
  by_cases h:eval f xs<ₚeval g xs
  · rw [ltIfYes _ _ _ _ _ h,constE]
    exact ⟨fun _=>h,fun _=>rfl⟩
  · have e : eval g xs≤ₚeval f xs:=(leOrLt (eval g xs) (eval f xs)).resolve_right h
    rw [ltIfNo _ _ _ _ _ e,Equations.zero]
    exact ⟨fun hf=>False.elim (Equations.nz Z hf.symm),fun hh=>False.elim (h hh)⟩

theorem ltAtomModel {M : Type} [Ops M] [Model M] (history : PR 2) (op : PR 3)
    (a b : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith ltSymbol [a,b] true)).holds ν ↔ (praNTerm a).val ν<ₚ(praNTerm b).val ν := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Fm.holds,Tm.valSucc,Tm.valZero]
  change eval (ltBit (.proj (0:Fin 2)) (.proj 1)) (fun i=>(praNTerm [a,b][i.val]).val ν)=Aperture.PRA.O ↔ _
  rw [ltBitModel,Equations.proj,Equations.proj]
  rfl

theorem ltAtomNegModel {M : Type} [Ops M] [Model M] (history : PR 2) (op : PR 3)
    (a b : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith ltSymbol [a,b] false)).holds ν ↔ ¬(praNTerm a).val ν<ₚ(praNTerm b).val ν :=
  (modelArithNeg ν history op (.arith ltSymbol [a,b] true) (by trivial)).trans (not_congr (ltAtomModel history op a b ν))

theorem eqAtomNegModel {M : Type} [Ops M] [Model M] (history : PR 2) (op : PR 3)
    (a b : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith eqSymbol [a,b] false)).holds ν ↔ ¬(praNTerm a).val ν=(praNTerm b).val ν :=
  (modelArithNeg ν history op (.arith eqSymbol [a,b] true) (by trivial)).trans (not_congr (eqAtomModel history op a b ν))

theorem notLTZeroClausePRA (history : PR 2) (op : PR 3) (a : NTerm) :
    ClauseProof history op [.arith ltSymbol [a,.num 0] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(ltAtomNegModel history op a (.num 0) ν).mpr ?_⟩
  rw [modelNTermZero]
  intro h
  exact notLT _ (leTrans h (leZ _))

theorem predecessorTransferClausePRA (history : PR 2) (op : PR 3) (x y z : NTerm) :
    ClauseProof history op [.arith ltSymbol [z,x] true,.arith ltSymbol [z,y] false,.arith ltSymbol [y,x.succ] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases h:(praNTerm z).val ν<ₚ(praNTerm y).val ν
  · by_cases hy:(praNTerm y).val ν<ₚ(praNTerm x.succ).val ν
    · rw [modelNTermSucc] at hy
      exact ⟨_,by simp,(ltAtomModel history op z x ν).mpr (leTrans h (lePred hy))⟩
    · exact ⟨_,by simp,(ltAtomNegModel history op y x.succ ν).mpr hy⟩
  · exact ⟨_,by simp,(ltAtomNegModel history op z y ν).mpr h⟩

theorem successorSplitClausePRA (history : PR 2) (op : PR 3) (x y : NTerm) :
    ClauseProof history op [.arith ltSymbol [y,x] true,.arith eqSymbol [y,x] true,.arith ltSymbol [y,x.succ] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases h:(praNTerm y).val ν<ₚ(praNTerm x.succ).val ν
  · rw [modelNTermSucc] at h
    rcases ltOrEq (lePred h) with hl|he
    · exact ⟨_,by simp,(ltAtomModel history op y x ν).mpr hl⟩
    · exact ⟨_,by simp,(eqAtomModel history op y x ν).mpr he⟩
  · exact ⟨_,by simp,(ltAtomNegModel history op y x.succ ν).mpr h⟩

#print axioms predecessorTransferClausePRA
#print axioms successorSplitClausePRA
end ParameterFreeReaders.Buchholz.ID.Candidates
