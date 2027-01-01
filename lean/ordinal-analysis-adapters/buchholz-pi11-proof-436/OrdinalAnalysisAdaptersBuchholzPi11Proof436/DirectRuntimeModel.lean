import OrdinalAnalysisAdaptersBuchholzPi11Proof436.GuardedClauseModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeShapeModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeLastRawModel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem directNumeralM (history : PR 2) (op : PR 3) (v : M) :
    directModel history op 1 [v] ↔
      v=packM [modelNumeral 0,slot (modelNumeral 1) v] := by
  unfold directModel
  change eval (eqBit (argPR 1 0) (packPRList [constant 0,atPR (argPR 1 0) 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem directLambdaM (history : PR 2) (op : PR 3) (v : M) :
    directModel history op 3 [v] ↔
      v=packM [modelNumeral 1,slot (modelNumeral 1) v,slot (modelNumeral 2) v] := by
  unfold directModel
  change eval (eqBit (argPR 1 0) (packPRList [constant 1,atPR (argPR 1 0) 1,atPR (argPR 1 0) 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem directPolyM (history : PR 2) (op : PR 3) (v : M) :
    directModel history op 5 [v] ↔
      v=packM [modelNumeral 2,slot (modelNumeral 1) v,slot (modelNumeral 2) v] := by
  unfold directModel
  change eval (eqBit (argPR 1 0) (packPRList [constant 2,atPR (argPR 1 0) 1,atPR (argPR 1 0) 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=1) _ 0 (by decide)]
  rfl

theorem directRetM (history : PR 2) (op : PR 3) (v k c : M) :
    directModel history op 7 [v,k,c] ↔
      c=packM [modelNumeral 1,v,k] := by
  unfold directModel
  change eval (eqBit (argPR 3 2) (packPRList [constant 1,argPR 3 0,argPR 3 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=3) _ 0 (by decide),argPRM (n:=3) _ 1 (by decide),argPRM (n:=3) _ 2 (by decide)]
  rfl

theorem directCallM (history : PR 2) (op : PR 3) (v a k c : M) :
    directModel history op 9 [v,a,k,c] ↔
      c=packM [modelNumeral 2,v,a,k] := by
  unfold directModel
  change eval (eqBit (argPR 4 3) (packPRList [constant 2,argPR 4 0,argPR 4 1,argPR 4 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=4) _ 0 (by decide),argPRM (n:=4) _ 1 (by decide),argPRM (n:=4) _ 2 (by decide),argPRM (n:=4) _ 3 (by decide)]
  rfl

theorem directEvalM (history : PR 2) (op : PR 3) (t e k c : M) :
    directModel history op 11 [t,e,k,c] ↔
      c=packM [modelNumeral 0,t,e,k] := by
  unfold directModel
  change eval (eqBit (argPR 4 3) (packPRList [constant 0,argPR 4 0,argPR 4 1,argPR 4 2])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=4) _ 0 (by decide),argPRM (n:=4) _ 1 (by decide),argPRM (n:=4) _ 2 (by decide),argPRM (n:=4) _ 3 (by decide)]
  rfl

theorem directOpenM (history : PR 2) (op : PR 3) (v k c : M) :
    directModel history op 13 [v,k,c] ↔
      c=packM [modelNumeral 0,slot (modelNumeral 1) v,slot (modelNumeral 2) v,k] := by
  unfold directModel
  change eval (eqBit (argPR 3 2) (packPRList [constant 0,atPR (argPR 3 0) 1,atPR (argPR 3 0) 2,argPR 3 1])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=3) _ 0 (by decide),argPRM (n:=3) _ 1 (by decide),argPRM (n:=3) _ 2 (by decide)]
  rfl

theorem directLoopM (history : PR 2) (op : PR 3) (i n z f k c : M) :
    directModel history op 23 [i,n,z,f,k,c] ↔
      c=packM [modelNumeral 3,i,n,z,f,k] := by
  unfold directModel
  change eval (eqBit (argPR 6 5) (packPRList [constant 3,argPR 6 0,argPR 6 1,argPR 6 2,argPR 6 3,argPR 6 4])) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,packPRListM]
  simp only [List.map_cons,List.map_nil,constantM,atPRM,argPRM (n:=6) _ 0 (by decide),argPRM (n:=6) _ 1 (by decide),argPRM (n:=6) _ 2 (by decide),argPRM (n:=6) _ 3 (by decide),argPRM (n:=6) _ 4 (by decide),argPRM (n:=6) _ 5 (by decide)]
  rfl

theorem directStepM (history : PR 2) (op : PR 3) (c x d : M) :
    directModel history op stepSymbol [c,x,d] ↔
      at2 (ParameterFreeReaders.Numeric.runtimePR op) x d=S c := by
  unfold directModel
  change eval (eqBit (two (ParameterFreeReaders.Numeric.runtimePR op) (argPR 3 1) (argPR 3 2)) (inc (argPR 3 0))) _ = Aperture.PRA.O ↔ _
  rw [Source.eqBitModel,twoE,incE,argPRM _ _ (by decide),argPRM _ _ (by decide),argPRM _ _ (by decide)]
  rfl
#print axioms directStepM
end ParameterFreeReaders.Buchholz.ID.Candidates
