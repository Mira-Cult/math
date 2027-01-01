import OrdinalAnalysisAdaptersPASchematic436.GeneralTemplateSpecialization
import OrdinalAnalysisAdaptersPASchematic436.GraphLawInstances
import OrdinalAnalysisAdaptersPAClockReflection436.DirectLawCertificates
import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem termEnvAbsent (args:List (Nat×PR k))(E:Nat→PR k)(i:Nat)
    (h:i∉args.map Prod.fst):termTemplateEnv args E i=E i := by
  induction args generalizing E with
  | nil=>rfl
  | cons a more ih=>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    unfold termTemplateEnv
    simp only [List.foldl_cons]
    change termTemplateEnv more (updateTemplateEnv E a.1 a.2) i=E i
    rw [ih _ h.2,updateTemplateEnv,ite_eq_right h.1]

theorem termEnvMember (args:List (Nat×PR k))(E:Nat→PR k)(i:Nat)(t:PR k)
    (h:(i,t)∈args)(hi:(args.map Prod.fst).Nodup):
    termTemplateEnv args E i=t := by
  induction args generalizing E with
  | nil=>contradiction
  | cons a more ih=>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.nodup_cons] at hi
    unfold termTemplateEnv
    simp only [List.foldl_cons]
    change termTemplateEnv more (updateTemplateEnv E a.1 a.2) i=t
    rcases h with rfl|h
    · rw [termEnvAbsent _ _ _ hi.1,updateTemplateEnv,ite_eq_left rfl]
    · exact ih _ h hi.2

def termPosEnv {n:Nat}(xs:Fin n→PR k):Nat→PR k:=
  fun i=>if h:i<n then xs ⟨i,h⟩ else mkZero

theorem termPosEnvExact {n:Nat}(xs:Fin n→PR k):
    termTemplateEnv (posArgs xs) zeroTemplateEnv=termPosEnv xs := by
  funext i
  unfold termPosEnv
  by_cases h:i<n
  · rw [dite_eq_left h]
    apply termEnvMember
    · unfold posArgs
      apply List.mem_ofFn.mpr
      exact ⟨⟨i,h⟩,rfl⟩
    · rw [posArgsNames];exact List.nodup_range
  · rw [dite_eq_right h,termEnvAbsent]
    · rfl
    · rw [posArgsNames];exact fun e=>h (List.mem_range.mp e)

theorem termPosEnvValid {n:Nat}(xs:Fin n→PR k)(v:Fin k→M)
    (h:∀i,VTerm (eval (xs i) v)) : ∀i,VTerm (eval (termPosEnv xs i) v) := by
  intro i;unfold termPosEnv;split
  · exact h _
  · exact validZero _

def positionalTermProof {n:Nat}(body:PALogic.Spec.PA.Form)(c:Nat)(o:PR k)(xs:Fin n→PR k):PR k:=
  let law:=graphClose n body
  let initial:=normalizeFixedProof law c o
  templateTermSpecialize o zeroTemplateEnv body initial (posArgs xs)

theorem positionalTermProofValid {n:Nat}(body:PALogic.Spec.PA.Form)(c:Nat)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (h:test checkedPR c (encodeFormula (graphClose n body))=1)
    (closed:(L2Logic.L2.ofPA (graphClose n body)).freeNumVars=[])
    (bound:lit (formCode (graphClose n body))<ₚ eval o v)
    (hx:∀ i,LowTerm o (xs i) v):
    VProof (eval (positionalTermProof body c o xs) v) (eval (templateForm o (termPosEnv xs) body) v) := by
  have init:=normalizeFixedProofValid (graphClose n body) c o v h closed bound
  have eq:closeTemplate ((posArgs xs).map Prod.fst) body=graphClose n body:=by rw [posArgsNames];rfl
  have hinit:VProof (eval (normalizeFixedProof (graphClose n body) c o) v)
    (eval (templateForm o zeroTemplateEnv (closeTemplate ((posArgs xs).map Prod.fst) body)) v):=by rw [eq];exact init
  have ha:∀ a∈posArgs xs,LowTerm o a.2 v:=by
    intro a h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    exact hx i
  have out:=templateTermSpecializeValid o zeroTemplateEnv body _ (posArgs xs) v (lowZeroEnv o v) ha hinit
  rw [termPosEnvExact] at out
  exact out

def directLawInstance {n:Nat}(r:GraphMacro n)(c:Nat)(o:PR k)(xs:Fin n→PR k):PR k:=
  positionalTermProof (positionalBody r) c o xs

theorem directLawInstanceValid {n:Nat}(r:GraphMacro n)(c:Nat)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (h:test checkedPR c (encodeFormula (positionalLaw r))=1)
    (bound:lit (formCode (positionalLaw r))<ₚ eval o v)
    (hx:∀i,LowTerm o (xs i) v):
    VProof (eval (directLawInstance r c o xs) v) (eval (template o r xs) v) := by
  have hp:=positionalTermProofValid (positionalBody r) c o xs v h (positionalLawClosed r) bound hx
  have hE:=termPosEnvValid xs v (fun i=>(hx i).1)
  have eq:=templateEq r (fun i=>.var i.val) o xs (termPosEnv xs) v (fun i=>(hx i).1) hE (by
    intro i
    unfold templateTerm termPosEnv
    rw [dite_eq_left i.isLt])
  rw [eq]
  exact hp
#print axioms directLawInstanceValid
end PALogic.Schematic.Numeric
