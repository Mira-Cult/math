import PRAL2BridgeMathlib436.LiteralSoundnessInduction

/-! Exact decorated source certificate soundness reduces to proof-body
soundness, in the literal target object calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def certBody : PR 3 := one second (.proj 1)
def certArgs : Fin 2→PR 3 := Fin.cases (.proj 0) (Fin.cases certBody Fin.elim0)
def certAccepted : PR 3 := .comp bodyAccepted certArgs
def certConclusion : PR 3 := .comp bodyConclusion certArgs
def certConclusionMatches : PR 3 := isEqPR certConclusion (.proj 2)

theorem pushThree {M : Type} (xs : Fin 3→M) : Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) (Aperture.PRA.push (xs 2) Fin.elim0))=xs := by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i

theorem certModelFacts {M : Type} [Ops M] [Model M] (xs : Fin 3→M) (h:eval checkRawLiteral xs=O) :
    eval certAccepted xs=O ∧ eval certConclusionMatches xs=O := by
  have e : eval checkRawLiteral xs=eval checkRawLiteral (environment3 (xs 0) (xs 1) (xs 2)):=by
    unfold environment3
    rw [pushThree]
  rw [e,checkRawModel] at h
  split at h
  · rename_i facts
    have g0 : eval (certArgs 0) xs=xs 0:=by rw [certArgs,Fin.cases_zero,Equations.proj]
    have g1 : eval (certArgs 1) xs=G (xs 1):=by
      change eval certBody xs=_
      rw [certBody,oneE,Equations.proj];rfl
    simp only [certAccepted,certConclusionMatches,isEqPRModel,certConclusion,Equations.comp,bodyAcceptedM,bodyConclusionM,
      g0,g1,Equations.proj]
    simp [facts.1,facts.2.2,O]
  · exact False.elim (Equations.nz Z h.symm)

theorem certFacts (ts : Fin 3→Term) (h : D T Γ (graph checkRawLiteral ts (.num 1))) :
    D T Γ (graph certAccepted ts (.num 1)) ∧ D T Γ (graph certConclusionMatches ts (.num 1)) :=
  ⟨graphFromModelPredicateImp _ _ (fun _ _ _ xs a=>(certModelFacts xs a).1) ts h,
    graphFromModelPredicateImp _ _ (fun _ _ _ xs a=>(certModelFacts xs a).2) ts h⟩

theorem certComposeValue (p : PR 2) (e n q v c : Term)
    (dv : D T Γ (graph certBody (terms3 e n q) v)) :
    D T Γ (graph (.comp p certArgs) (terms3 e n q) c) ↔ D T Γ (graph p (terms2 e v) c) := by
  apply graphCompValues p certArgs
  intro i
  refine Fin.cases (eqRefl _) (fun j=>Fin.cases dv (fun l=>Fin.elim0 l) j) i

theorem certificateSoundFromBody (S : Nat) (e n q a b : Term)
    (sound : D T Γ ((Relation.all (bodySound S bodyAccepted bodyConclusion)).compile (Fin.cases e Fin.elim0)))
    (ok : D T Γ (graph checkRawLiteral (terms3 e n q) (.num 1))) :
    D T Γ (satAt S q a b) := by
  let ts:=terms3 e n q
  obtain ⟨acc,matchCode⟩:=certFacts ts ok
  apply withGraphValue certBody ts _ []
  intro v _ dv
  let Δ:=Γ++[graph certBody ts (.var v)]
  have ext : ∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have s := Relation.allCompileElim (bodySound S bodyAccepted bodyConclusion) (Fin.cases e Fin.elim0) (.var v) (weaken sound ext)
  have acc' : D T Δ (graph bodyAccepted (terms2 e (.var v)) (.num 1)) :=
    (certComposeValue bodyAccepted e n q (.var v) (.num 1) dv).mp (weaken acc ext)
  have truth := bodySoundTruth S bodyAccepted bodyConclusion e (.var v) s acc'
  have matchq : D T Δ (graph certConclusion ts q) :=
    (eqTestGraph certConclusion (.proj 2) ts q (weaken matchCode ext)).mpr (eqRefl _)
  have val : D T Δ (graph bodyConclusion (terms2 e (.var v)) q) :=
    (certComposeValue bodyConclusion e n q (.var v) q dv).mp matchq
  exact bodyTruthElim S bodyConclusion e (.var v) a b q truth val

#print axioms certificateSoundFromBody
end L2Logic.CodedOmega.Literal.L2Transfer
