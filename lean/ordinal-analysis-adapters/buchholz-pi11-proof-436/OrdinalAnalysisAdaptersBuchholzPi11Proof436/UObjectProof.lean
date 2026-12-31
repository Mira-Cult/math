import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RestrictedCutProof
import ParameterFreeReadersCoding.BuchholzUImageCode
import L2Logic.ArithmeticRelations

/-! A literal Pi11-CA0 proof for the actual finite U_N grammar's
primitive-recursive numerical image. The image is introduced by one
arithmetical comprehension and the verified finite-cut restriction
theorem is instantiated with its set. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.PRRepresentation PALogic.Spec.PA
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
open LogicCommon.Hilbert
open Aperture.KB Aperture.Bridge Aperture.Code
attribute [local irreducible] PALogic.PRRepresentation.compile imagePR canonical

def imageIndex (N : Nat) : Nat := finiteIndex N+1

def imageGraph (N : Nat) : F :=
  L2Logic.L2.ofPA (compile imagePR (fun i=>if i.val=0 then .num N else .var 0) (.num 1))

def imageDefinition (N : Nat) : F :=
  .all0 0 (.iff (.mem (.var 0) (imageIndex N+1)) (imageGraph N))

def imageTI (N : Nat) : F :=
  .all1 (imageIndex N+2)
    (canonical actualAtoms [] [] (transfinite
      ((finiteCutFormula (imageIndex N) 1).conj (rowAtom (imageIndex N) (.var 0)))
      orderTemplate (rowAtom (imageIndex N+1) (.var 0))))

def generatedUFormula (N : Nat) : F :=
  .ex1 (imageIndex N+1) (.and (imageDefinition N) (imageTI N))

theorem imageDefinitionExists (N : Nat) :
    L2Logic.Pi11CA0.Derives (.ex1 (imageIndex N+1) (imageDefinition N)) := by
  let d : L2Logic.Pi11CA0.Data := ⟨0,imageIndex N+1,imageGraph N⟩
  exact .extra ⟨d,⟨L2Logic.Pi11CA0.arithPi11 _ (L2Logic.CodedOmega.Arithmetic.ofPA_arith _),by simp [d,imageGraph,L2Logic.ofPA_freeSetVars_nil]⟩,rfl⟩

theorem generatedUPi11Derives (N : Nat) : L2Logic.Pi11CA0.Derives (generatedUFormula N) := by
  apply show D PiT [] (generatedUFormula N) from ?_
  apply ex1Elim (lift (imageDefinitionExists N))
  · have d : D PiT [imageDefinition N] (imageTI N) :=
      all1Self (lift (finiteCutAllSubsetsDerives (imageIndex N) 1 (by unfold imageIndex; omega)))
    have defn : D PiT [imageDefinition N] (imageDefinition N):=hyp (by simp)
    have body : D PiT [imageDefinition N] (.and (imageDefinition N) (imageTI N)) := (under PiT [imageDefinition N]).and_intro defn d
    apply ex1Intro (safeSetSelf (imageIndex N+1) _)
    rw [substSetSelf]
    change D PiT [imageDefinition N] (.and (imageDefinition N) (imageTI N))
    exact body
  · simp
  · simp [generatedUFormula,Form.ex1,Form.freeSetVars]

theorem imageGraphExact {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (N : Nat) :
    (imageGraph N).holdsIndexed M a s ↔ test imagePR N (a 0)=1 := by
  unfold imageGraph
  rw [L2Logic.Arithmetized.Relation.ofPA_indexed,compileCorrect]
  rw [PALogic.PATrace.eval_num]
  change imagePR.eval (fun i : Fin 2=>(if i.val=0 then PALogic.Spec.PA.Term.num N else .var 0).eval a)=1 ↔ _
  have eq : (fun i : Fin 2=>(if i.val=0 then PALogic.Spec.PA.Term.num N else .var 0).eval a)=
      Aperture.Bridge.cons N (Aperture.Bridge.cons (a 0) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) i
    · exact PALogic.PATrace.eval_num _ _
    · rfl
  rw [eq]
  rfl

#print axioms generatedUPi11Derives
#print axioms imageGraphExact
end ParameterFreeReaders.ObjectID.Named
