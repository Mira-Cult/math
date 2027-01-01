import OrdinalAnalysisAdaptersPASchematic436.ClosedTemplateSpecialization
import OrdinalAnalysisAdaptersPASchematic436.GraphLawScope
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def posArgs {m:Nat}(ts:Fin m→PR k):List (Nat×PR k) := List.ofFn (fun i=>(i.val,ts i))

theorem posArgsNames {m:Nat}(ts:Fin m→PR k):(posArgs ts).map Prod.fst=List.range m := by
  apply List.ext_getElem
  · simp [posArgs]
  · intro i h1 h2
    simp [posArgs,List.getElem_ofFn,List.getElem_range]

theorem envAbsent (args:List (Nat×PR k))(E:Nat→PR k)(i:Nat)
    (h:i∉args.map Prod.fst):numeralTemplateEnv args E i=E i := by
  induction args generalizing E with
  | nil=>rfl
  | cons a more ih=>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    unfold numeralTemplateEnv
    simp only [List.foldl_cons]
    change numeralTemplateEnv more (updateTemplateEnv E a.1 (numeralAt a.2)) i=E i
    rw [ih _ h.2,updateTemplateEnv,ite_eq_right h.1]

theorem envMember (args:List (Nat×PR k))(E:Nat→PR k)(i:Nat)(n:PR k)
    (h:(i,n)∈args)(distinct:(args.map Prod.fst).Nodup):
    numeralTemplateEnv args E i=numeralAt n := by
  induction args generalizing E with
  | nil=>contradiction
  | cons a more ih=>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.nodup_cons] at distinct
    unfold numeralTemplateEnv
    simp only [List.foldl_cons]
    change numeralTemplateEnv more (updateTemplateEnv E a.1 (numeralAt a.2)) i=numeralAt n
    rcases h with rfl|h
    · rw [envAbsent _ _ _ distinct.1,updateTemplateEnv,ite_eq_left rfl]
    · exact ih _ h distinct.2

theorem posArgsEnv {m:Nat}(ts:Fin m→PR k)(i:Nat):
    numeralTemplateEnv (posArgs ts) zeroTemplateEnv i=
      if h:i<m then numeralAt (ts ⟨i,h⟩) else mkZero := by
  by_cases h:i<m
  · rw [dite_eq_left h]
    apply envMember
    · unfold posArgs
      apply List.mem_ofFn.mpr
      exact ⟨⟨i,h⟩,rfl⟩
    · rw [posArgsNames];exact List.nodup_range
  · rw [dite_eq_right h,envAbsent]
    · rfl
    · rw [posArgsNames];exact fun e=>h (List.mem_range.mp e)

def fixedLawInstanceProof {m:Nat}(body:PALogic.Spec.PA.Form)(c:Nat)(o:PR k)(ts:Fin m→PR k):PR k :=
  let law:=graphClose m body
  let initial:=normalizeFixedProof law c o
  templateNumeralSpecialize o zeroTemplateEnv body initial (posArgs ts)

theorem fixedLawInstanceValid {m:Nat}(body:PALogic.Spec.PA.Form)(c:Nat)(o:PR k)(ts:Fin m→PR k)(v:Fin k→M)
    (h:test checkedPR c (encodeFormula (graphClose m body))=1)
    (closed:(ofPA (graphClose m body)).freeNumVars=[])
    (bound:lit (formCode (graphClose m body))<ₚ eval o v):
    VProof (eval (fixedLawInstanceProof body c o ts) v)
      (eval (templateForm o (fun i=>if h:i<m then numeralAt (ts ⟨i,h⟩) else mkZero) body) v) := by
  have init:=normalizeFixedProofValid (graphClose m body) c o v h closed bound
  have eq:closeTemplate ((posArgs ts).map Prod.fst) body=graphClose m body:=by rw [posArgsNames];rfl
  have hinit:VProof (eval (normalizeFixedProof (graphClose m body) c o) v)
    (eval (templateForm o zeroTemplateEnv (closeTemplate ((posArgs ts).map Prod.fst) body)) v):=by rw [eq];exact init
  have out:=templateNumeralSpecializeValid o zeroTemplateEnv body _ (posArgs ts) v (zeroTemplateEnvClosed v) hinit
  have envEq:numeralTemplateEnv (posArgs ts) zeroTemplateEnv=(fun i=>if h:i<m then numeralAt (ts ⟨i,h⟩) else mkZero):=funext (posArgsEnv ts)
  rw [envEq] at out
  exact out
#print axioms fixedLawInstanceValid
end PALogic.Schematic.Numeric
