import OrdinalAnalysisAdaptersPASchematic436.GraphProofData
import OrdinalAnalysisAdaptersPASchematic436.GraphLawCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def tupleAppend {m n:Nat}(xs:Fin m→PR k)(ys:Fin n→PR k):Fin (m+n)→PR k :=
  fun i=>if h:i.val<m then xs ⟨i.val,h⟩ else ys ⟨i.val-m,by omega⟩
theorem tupleAppendL {m n:Nat}(xs:Fin m→PR k)(ys:Fin n→PR k)(i:Fin m):
    tupleAppend xs ys ⟨i.val,by omega⟩=xs i := by
  unfold tupleAppend
  rw [dite_eq_left i.isLt]
theorem tupleAppendR {m n:Nat}(xs:Fin m→PR k)(ys:Fin n→PR k)(i:Fin n):
    tupleAppend xs ys ⟨m+i.val,by omega⟩=ys i := by
  unfold tupleAppend
  rw [dite_eq_right (show ¬m+i.val<m from by omega)]
  congr 1
  apply Fin.ext
  simp

def tupleOne (x:PR k):Fin 1→PR k:=fun _=>x
def tupleThree (n u out:PR k):Fin 3→PR k:=Fin.cases n (Fin.cases u (fun _=>out))

def posEnv {m:Nat}(ts:Fin m→PR k):Nat→PR k :=
  fun i=>if h:i<m then numeralAt (ts ⟨i,h⟩) else mkZero
theorem posEnvValid {m:Nat}(ts:Fin m→PR k)(v:Fin k→M)(i:Nat):VTerm (eval (posEnv ts i) v) := by
  unfold posEnv;split
  · exact numeralAtValid _ _
  · exact validZero _

def graphNumeral {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k):PR k:=
  graphTemplate p o (fun i=>numeralAt (ts i)) (numeralAt u)
theorem graphNumeralValid {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M):
    VForm (eval (graphNumeral p o ts u) v):=graphTemplateValid _ _ _ _ _ (fun _=>numeralAtValid _ _) (numeralAtValid _ _)
theorem graphNumeralCongr {m:Nat}(p:PR m)(o o':PR k)(ts us:Fin m→PR k)(t u:PR k)(v:Fin k→M)
    (hargs:∀ i,eval (ts i) v=eval (us i) v)(hres:eval t v=eval u v)(ho:eval o v=eval o' v):
    eval (graphNumeral p o ts t) v=eval (graphNumeral p o' us u) v := by
  apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun _=>numeralAtValid _ _) (numeralAtValid _ _) (numeralAtValid _ _)
  · intro i;simp only [numeralAt,oneE,hargs i]
  · simp only [numeralAt,oneE,hres]
  · exact ho

theorem compPosLeft {m n:Nat}(xs:Fin m→PR k)(zs:Fin n→PR k)(out:PR k)(i:Fin m):
    posEnv (tupleAppend (tupleAppend xs zs) (tupleOne out)) i.val=numeralAt (xs i) := by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  rw [tupleAppendL _ _ (⟨i.val,by omega⟩:Fin (m+n)),tupleAppendL _ _ i]

theorem compPosMid {m n:Nat}(xs:Fin m→PR k)(zs:Fin n→PR k)(out:PR k)(i:Fin n):
    posEnv (tupleAppend (tupleAppend xs zs) (tupleOne out)) (m+i.val)=numeralAt (zs i) := by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  rw [tupleAppendL _ _ (⟨m+i.val,by omega⟩:Fin (m+n)),tupleAppendR _ _ i]

theorem compPosLast {m n:Nat}(xs:Fin m→PR k)(zs:Fin n→PR k)(out:PR k):
    posEnv (tupleAppend (tupleAppend xs zs) (tupleOne out)) (m+n)=numeralAt out := by
  unfold posEnv
  rw [dite_eq_left (by omega)]
  change numeralAt (tupleAppend (tupleAppend xs zs) (tupleOne out) ⟨m+n+(0:Fin 1).val,by omega⟩)=_
  rw [tupleAppendR _ _ (0:Fin 1)]
  rfl

def compGraphProof {m n:Nat}(f:PR n)(gs:Fin n→PR m)(cert:Nat)(o:PR k)
    (xs:Fin m→PR k)(zs:Fin n→PR k)(out:PR k)(cs:Fin n→PR k)(cf:PR k):PR k :=
  let fs:=List.ofFn fun i=>graphNumeral (gs i) o xs (zs i)
  let c:=graphConjProof (List.ofFn fun i=>(graphNumeral (gs i) o xs (zs i),cs i))
  let P:=graphConjCode fs
  let Q:=graphNumeral f o zs out
  let R:=graphNumeral (.comp f gs) o xs out
  let law:=fixedLawInstanceProof (graphCompBody f gs) cert o (tupleAppend (tupleAppend xs zs) (tupleOne out))
  mpProof Q R (mpProof P (mkImp Q R) law c) cf

theorem compGraphProofValid {m n:Nat}(f:PR n)(gs:Fin n→PR m)(cert:Nat)(o:PR k)
    (xs:Fin m→PR k)(zs:Fin n→PR k)(out:PR k)(cs:Fin n→PR k)(cf:PR k)(v:Fin k→M)
    (hcert:test checkedPR cert (encodeFormula (graphCompLaw f gs))=1)
    (bound:lit (formCode (graphCompLaw f gs))<ₚ eval o v)
    (hc:∀ i,VProof (eval (cs i) v) (eval (graphNumeral (gs i) o xs (zs i)) v))
    (hf:VProof (eval cf v) (eval (graphNumeral f o zs out) v)):
    VProof (eval (compGraphProof f gs cert o xs zs out cs cf) v) (eval (graphNumeral (.comp f gs) o xs out) v) := by
  let args:=tupleAppend (tupleAppend xs zs) (tupleOne out)
  let E:=posEnv args
  let fs:=List.ofFn fun i=>graphNumeral (gs i) o xs (zs i)
  let c:=graphConjProof (List.ofFn fun i=>(graphNumeral (gs i) o xs (zs i),cs i))
  let P:=graphConjCode fs
  let Q:=graphNumeral f o zs out
  let R:=graphNumeral (.comp f gs) o xs out
  let law:=fixedLawInstanceProof (graphCompBody f gs) cert o args
  have hl:=fixedLawInstanceValid (graphCompBody f gs) cert o args v hcert (graphCompLawClosed f gs) bound
  change VProof (eval law v) (eval (templateForm o E (graphCompBody f gs)) v) at hl
  rw [graphCompInstanceEq _ _ _ _ _ (posEnvValid args v)] at hl
  have hL:(fun i:Fin m=>E i.val)=(fun i=>numeralAt (xs i)):=funext (compPosLeft xs zs out)
  have hM:(fun i:Fin n=>E (m+i.val))=(fun i=>numeralAt (zs i)):=funext (compPosMid xs zs out)
  have hR:E (m+n)=numeralAt out:=compPosLast xs zs out
  unfold graphCompInstance at hl
  change VProof (eval law v) (eval (mkImp (graphConjCode (List.ofFn fun j=>graphTemplate (gs j) o (fun i=>E i.val) (E (m+j.val)))) (mkImp (graphTemplate f o (fun j=>E (m+j.val)) (E (m+n))) (graphTemplate (.comp f gs) o (fun i=>E i.val) (E (m+n))))) v) at hl
  -- Exact positional environment equalities, not just graph truth.
  have hmid (i:Fin n):E (m+i.val)=numeralAt (zs i):=compPosMid xs zs out i
  rw [hL,hM,hR] at hl
  have hs:(List.ofFn fun j=>graphTemplate (gs j) o (fun i=>numeralAt (xs i)) (E (m+j.val)))=fs:=by
    unfold fs
    congr 1
    funext i
    rw [hmid]
    rfl
  rw [hs] at hl
  have hp:VProof (eval c v) (eval P v):=by
    unfold c P
    have h:=graphConjProofValid (List.ofFn fun i=>(graphNumeral (gs i) o xs (zs i),cs i)) v (fun x hx=>by
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      exact hc i)
    rw [List.map_ofFn] at h
    exact h
  have hq:VForm (eval Q v):=(proofRead hf).2.2
  have hr:VForm (eval R v):=graphNumeralValid _ _ _ _ _
  exact mpProofValid _ _ _ _ v (mpProofValid _ _ _ _ v hl hp (validImp _ _ v hq hr)) hf hr

#print axioms compGraphProofValid
end PALogic.Schematic.Numeric
