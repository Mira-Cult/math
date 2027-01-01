import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathClausePRA
import ParameterFreeReadersCoding.RelativePathArithmeticMore
import ParameterFreeReadersCoding.RelativePathRecordRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (pathLookupPR pathSingletonPR pathExtendPR)
open ParameterFreeReaders.PackedWords (lengthPR)
attribute [local instance] Classical.propDecidable
theorem pathLookupForwardPRA (history : PR 2) (op : PR 3) (u x v n j y : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [v,j] y,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [u,j] y).neg,.arith ltSymbol [j,n] false] := by
  apply arithmeticImpModel history op _ [graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,x] v,
    graphAtom pathLookupPR [u,j] y,.arith ltSymbol [j,n] true] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn:=(pathLengthM history op u n ν).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGraphM history op u x v ν).mp (h _ (by simp))
  have hy:=(pathLookupGraphM history op u j y ν).mp (h _ (by simp))
  have hj:=(ltAtomModel history op j n ν).mp (h _ (by simp))
  apply (pathLookupGraphM history op v j y ν).mpr
  rw [hv,appendSlotL (by rwa [←hn]),hy]

theorem pathLookupNewPRA (history : PR 2) (op : PR 3) (u x v n : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [v,n] x,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg] := by
  apply arithmeticImpModel history op _ [graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,x] v]
    (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn:=(pathLengthM history op u n ν).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGraphM history op u x v ν).mp (h _ (by simp))
  apply (pathLookupGraphM history op v n x ν).mpr
  rw [hv,hn,appendSlotR (leR _),subSelf,slotZ]

theorem ltSuccDropPRA (history : PR 2) (op : PR 3) (x y : NTerm) :
    ClauseProof history op [.arith ltSymbol [x,y] true,.arith ltSymbol [x.succ,y] false] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [x.succ,y] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hl:=(ltAtomModel history op x.succ y ν).mp (h _ List.mem_cons_self)
  rw [modelNTermSucc] at hl
  exact (ltAtomModel history op x y ν).mpr (leTrans (leStep _) hl)

theorem ltSuccReflectPRA (history : PR 2) (op : PR 3) (x y : NTerm) :
    ClauseProof history op [.arith ltSymbol [x,y] true,.arith ltSymbol [x.succ,y.succ] false] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [x.succ,y.succ] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hl:=(ltAtomModel history op x.succ y.succ ν).mp (h _ List.mem_cons_self)
  rw [modelNTermSucc,modelNTermSucc] at hl
  exact (ltAtomModel history op x y ν).mpr (lePred hl)

theorem eqSuccPRA (history : PR 2) (op : PR 3) (x y : NTerm) :
    ClauseProof history op [.arith eqSymbol [x.succ,y.succ] true,.arith eqSymbol [x,y] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [x,y] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he:=(eqAtomModel history op x y ν).mp (h _ List.mem_cons_self)
  exact (eqAtomModel history op x.succ y.succ ν).mpr (by rw [modelNTermSucc,modelNTermSucc,he])

theorem lookupEqIndexPRA (history : PR 2) (op : PR 3) (u j k x : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [u,k] x,(graphAtom pathLookupPR [u,j] x).neg,.arith eqSymbol [j,k] false] := by
  apply arithmeticImpModel history op _ [graphAtom pathLookupPR [u,j] x,.arith eqSymbol [j,k] true]
    (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hx:=(pathLookupGraphM history op u j x ν).mp (h _ List.mem_cons_self)
  have he:=(eqAtomModel history op j k ν).mp (h _ (by simp))
  exact (pathLookupGraphM history op u k x ν).mpr (by rwa [he] at hx)

theorem pathLengthPosPRA (history : PR 2) (op : PR 3) (k : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,k.succ] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(ltAtomModel history op (.num 0) k.succ ν).mpr ?_⟩
  rw [modelNTermZero,modelNTermSucc]
  exact leSucc (leZ _)

theorem pathLastLtPRA (history : PR 2) (op : PR 3) (k : NTerm) :
    ClauseProof history op [.arith ltSymbol [k,k.succ] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(ltAtomModel history op k k.succ ν).mpr ?_⟩
  rw [modelNTermSucc]
  exact leR _

theorem lessOneEqZeroPRA (history : PR 2) (op : PR 3) (j : NTerm) :
    ClauseProof history op [.arith eqSymbol [j,.num 0] true,.arith ltSymbol [j,.num 1] false] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [j,.num 1] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hl:=(ltAtomModel history op j (.num 1) ν).mp (h _ List.mem_cons_self)
  change S ((praNTerm j).val ν) ≤ₚ (praNTerm ((NTerm.num 0).succ)).val ν at hl
  rw [modelNTermSucc,modelNTermZero] at hl
  apply (eqAtomModel history op j (.num 0) ν).mpr
  rw [modelNTermZero]
  rcases casesZS ((praNTerm j).val ν) with h|⟨k,h⟩
  · exact h
  · rw [h] at hl; exact False.elim (noSuccZ k (lePred hl))

theorem succNotLessOnePRA (history : PR 2) (op : PR 3) (j : NTerm) :
    ClauseProof history op [.arith ltSymbol [j.succ,.num 1] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(ltAtomNegModel history op j.succ (.num 1) ν).mpr ?_⟩
  intro h
  rw [modelNTermSucc] at h
  change S (S ((praNTerm j).val ν))≤ₚ(praNTerm ((NTerm.num 0).succ)).val ν at h
  rw [modelNTermSucc,modelNTermZero] at h
  exact noSuccZ _ (lePred h)

#print axioms pathLookupForwardPRA
#print axioms succNotLessOnePRA
end ParameterFreeReaders.Buchholz.ID.Candidates
