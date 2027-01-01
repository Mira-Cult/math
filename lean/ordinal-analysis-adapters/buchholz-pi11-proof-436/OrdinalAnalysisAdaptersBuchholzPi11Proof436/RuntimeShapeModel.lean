import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeModelCore
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem numeralAtomModel (history : PR 2) (op : PR 3) (v : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 1 [v] true)).holds ν ↔
      ((praNTerm v).val ν)=packM [modelNumeral 0,slot (modelNumeral 1) ((praNTerm v).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 1 1) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 1 0) (packPRList [constant 0,atPR (argPR 1 0) 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem lambdaAtomModel (history : PR 2) (op : PR 3) (v : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 3 [v] true)).holds ν ↔
      ((praNTerm v).val ν)=packM [modelNumeral 1,slot (modelNumeral 1) ((praNTerm v).val ν),slot (modelNumeral 2) ((praNTerm v).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 3 1) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 1 0) (packPRList [constant 1,atPR (argPR 1 0) 1,atPR (argPR 1 0) 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem polyAtomModel (history : PR 2) (op : PR 3) (v : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 5 [v] true)).holds ν ↔
      ((praNTerm v).val ν)=packM [modelNumeral 2,slot (modelNumeral 1) ((praNTerm v).val ν),slot (modelNumeral 2) ((praNTerm v).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 5 1) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 1 0) (packPRList [constant 2,atPR (argPR 1 0) 1,atPR (argPR 1 0) 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem retAtomModel (history : PR 2) (op : PR 3) (v k c : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 7 [v,k,c] true)).holds ν ↔
      ((praNTerm c).val ν)=packM [modelNumeral 1,((praNTerm v).val ν),((praNTerm k).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 7 3) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 3 2) (packPRList [constant 1,argPR 3 0,argPR 3 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=3) _ 0 (by decide),argPRM (n:=3) _ 1 (by decide),argPRM (n:=3) _ 2 (by decide)]
  rfl

theorem callAtomModel (history : PR 2) (op : PR 3) (v a k c : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 9 [v,a,k,c] true)).holds ν ↔
      ((praNTerm c).val ν)=packM [modelNumeral 2,((praNTerm v).val ν),((praNTerm a).val ν),((praNTerm k).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 9 4) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 4 3) (packPRList [constant 2,argPR 4 0,argPR 4 1,argPR 4 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=4) _ 0 (by decide),argPRM (n:=4) _ 1 (by decide),argPRM (n:=4) _ 2 (by decide),argPRM (n:=4) _ 3 (by decide)]
  rfl

theorem evalAtomModel (history : PR 2) (op : PR 3) (t e k c : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 11 [t,e,k,c] true)).holds ν ↔
      ((praNTerm c).val ν)=packM [modelNumeral 0,((praNTerm t).val ν),((praNTerm e).val ν),((praNTerm k).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 11 4) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 4 3) (packPRList [constant 0,argPR 4 0,argPR 4 1,argPR 4 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=4) _ 0 (by decide),argPRM (n:=4) _ 1 (by decide),argPRM (n:=4) _ 2 (by decide),argPRM (n:=4) _ 3 (by decide)]
  rfl

theorem openAtomModel (history : PR 2) (op : PR 3) (v k c : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 13 [v,k,c] true)).holds ν ↔
      ((praNTerm c).val ν)=packM [modelNumeral 0,slot (modelNumeral 1) ((praNTerm v).val ν),slot (modelNumeral 2) ((praNTerm v).val ν),((praNTerm k).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 13 3) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 3 2) (packPRList [constant 0,atPR (argPR 3 0) 1,atPR (argPR 3 0) 2,argPR 3 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=3) _ 0 (by decide),argPRM (n:=3) _ 1 (by decide),argPRM (n:=3) _ 2 (by decide)]
  rfl

theorem loopAtomModel (history : PR 2) (op : PR 3) (i n z f k c : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith 23 [i,n,z,f,k,c] true)).holds ν ↔
      ((praNTerm c).val ν)=packM [modelNumeral 3,((praNTerm i).val ν),((praNTerm n).val ν),((praNTerm z).val ν),((praNTerm f).val ν),((praNTerm k).val ν)] := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR history op 23 6) _ = Aperture.PRA.O ↔ _
  change eval (eqBit (argPR 6 5) (packPRList [constant 3,argPR 6 0,argPR 6 1,argPR 6 2,argPR 6 3,argPR 6 4])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=6) _ 0 (by decide),argPRM (n:=6) _ 1 (by decide),argPRM (n:=6) _ 2 (by decide),argPRM (n:=6) _ 3 (by decide),argPRM (n:=6) _ 4 (by decide),argPRM (n:=6) _ 5 (by decide)]
  rfl

#print axioms lambdaAtomModel
#print axioms loopAtomModel
end ParameterFreeReaders.Buchholz.ID.Candidates
