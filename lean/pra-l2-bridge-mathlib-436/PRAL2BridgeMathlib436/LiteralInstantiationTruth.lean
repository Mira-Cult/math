import PRAL2BridgeMathlib436.LiteralSubstitutionSound

/-! The actual instantiation axiom, with the assignment update chosen by
the original term or set-index evaluator. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair

def replacement {m : Nat} (num : Bool) (t a b : PR m) := if num then termEvalPR a t else lookupPR b t
def replacementArgs {m : Nat} (num : Bool) (t a b : PR m) : Fin (m+1)→PR m :=
  Fin.cases (replacement num t a b) (fun i=>.proj i)

theorem replacementPayload {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (tag : Nat)
    (ht:if num then tag=5 else tag=6) (x t p a b : PR m) (xs : Fin m→M) :
    eval (composeInputs (pair (shifted p) (pair (quantA tag a x) (quantB tag b x))) (replacementArgs num t a b)) xs =
    eval (pair p (pair (subAProg num x t a) (subBProg num x t b))) xs := by
  rw [evalComposeInputs]
  simp only [pairE,evalShifted,replacementArgs,Fin.cases_succ,Equations.proj]
  cases num
  · have e:tag=6:=ht;subst tag
    simp only [quantA,quantB,replacement,Bool.false_eq_true,show (6:Nat)≠5 from by decide,ite_false,ite_true,evalShifted,
      L2Logic.Arithmetized.push,incE,pairE,Fin.cases_succ,Fin.cases_zero,Equations.proj,subAProg,subBProg]
  · have e:tag=5:=ht;subst tag
    simp only [quantA,quantB,replacement,show (5:Nat)≠6 from by decide,ite_false,ite_true,evalShifted,
      L2Logic.Arithmetized.push,incE,pairE,Fin.cases_succ,Fin.cases_zero,Equations.proj,subAProg,subBProg]

theorem computedInstantiation {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (tag : Nat)
    (ht:if num then tag=5 else tag=6) (x t p a b : PR m) (ts : Fin m→Term)
    (ok:D T Γ (graph (subGuard num p x t) ts (.num 1))) :
    D T Γ ((satCode S (code2 3 (code2 tag x p) (subResult num p x t)) a b).compile ts) := by
  have tags:tag=5∨tag=6:=by cases num;exact Or.inr ht;exact Or.inl ht
  obtain ⟨vp,vs⟩:=subGuardValid num p x t ts ok
  apply computedImpIntro h _ _ a b ts (modelFormAllValid tag tags x p ts vp) vs
  apply introImp
  let Δ:=Γ++[(satCode S (code2 tag x p) a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have allProof: D T Δ ((Relation.all (quantBody S tag a b x p)).compile ts) :=
    (computedQuantTruth (h.weaken E) tag tags a b x p ts (weaken vp E)).mp
      (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  apply (computedSubstitutionIff (h.weaken E) num p x t a b ts (weaken ok E)).mpr
  apply withGraphValue (replacement num t a b) ts _ []
  intro v _ dv
  let J:=Δ++[graph (replacement num t a b) ts (.var v)]
  have JE : ∀ f∈Δ,f∈J:=fun f hf=>List.mem_append_left _ hf
  let us : Fin (m+1)→Term:=Fin.cases (.var v) ts
  let pr:=pair (shifted p) (pair (quantA tag a x) (quantB tag b x))
  have d: D T J ((Relation.mem S pr).compile us) :=
    Relation.allCompileElim (quantBody S tag a b x p) ts (.var v) (weaken allProof JE)
  have gs:∀ i,D T J (graph (replacementArgs num t a b i) ts (us i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T J (graph (replacementArgs num t a b i) ts (us i))) dv (fun j=>eqRefl _) i
  have q: D T J ((Relation.mem S (composeInputs pr (replacementArgs num t a b))).compile ts):=
    (Relation.memComposeInputs pr (replacementArgs num t a b) ts us S gs).mpr d
  exact (memConditionalEq S (subGuard num p x t) _ _ ts (weaken ok (fun f hf=>JE _ (E _ hf)))
    (fun M _ _ xs _=>replacementPayload num tag ht x t p a b xs)).mp q

#print axioms computedInstantiation
end L2Logic.CodedOmega.Literal.L2Transfer
