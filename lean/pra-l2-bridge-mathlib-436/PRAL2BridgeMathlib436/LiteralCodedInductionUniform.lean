import PRAL2BridgeMathlib436.LiteralCodedInduction

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem shiftedConstantL2 {m:Nat}(n:Nat):shifted (constant n:PR m)=constant n:=by
  unfold shifted
  induction n with
  | zero=>rfl
  | succ n ih=>simp [constant,inc,composeInputOne,ih]

theorem quantBodyNumbered (S x:Nat)(p:L2Logic.L2.Form):
    quantBody S 5 (.zero:PR 0) .zero (constant x) (fixedL2Code p)=codedInductionRelation S x p:=by
  unfold quantBody codedInductionRelation quantA quantB numberedAssignment fixedL2Code
  simp only [shiftedConstantL2,ite_true,show (5:Nat)≠6 from by decide]
  rfl

theorem unaryRelationInduction (r:Relation 1)
    (base:D T Γ (r.compile (fun _=>.zero)))
    (step:∀ v,D T (Γ++[r.compile (fun _=>.var v)]) (r.compile (fun _=>.succ (.var v)))):
    D T Γ ((Relation.all r).compile Fin.elim0):=by
  have eq (t:Term):Fin.cases t (Fin.elim0 : Fin 0→Term)=(fun _ : Fin 1=>t):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  apply compileInduction r Fin.elim0
  · rw [eq];exact base
  · intro v _ _
    rw [eq,eq];exact step v

theorem codedInductionAll {R S:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)(x:Nat)
    (base:L2Logic.ACA0.Derives harmlessTheory (p.subst0 x .zero))
    (step:L2Logic.ACA0.Derives harmlessTheory (.imp p (p.subst0 x (.succ (.var x))))):
    D T Γ ((Relation.all (codedInductionRelation S x p)).compile Fin.elim0):=by
  refine unaryRelationInduction (codedInductionRelation S x p) (codedInductionBase h p x base) ?_
  intro v
  let Δ:=Γ++[(codedInductionRelation S x p).compile (fun _=>.var v)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have h':ModelClauses T Δ R S:=ModelClauses.weaken' h ext
  have old:D T Δ ((codedInductionRelation S x p).compile (fun _=>.var v)):=hyp (by simp [Δ])
  exact codedInductionStep h' p x (.var v) step old

theorem codedInductionUniform {R S:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)(x:Nat)
    (base:L2Logic.ACA0.Derives harmlessTheory (p.subst0 x .zero))
    (step:L2Logic.ACA0.Derives harmlessTheory (.imp p (p.subst0 x (.succ (.var x))))):
    D T Γ (satAt S (.num (formCode (.all0 x p))) .zero .zero):=by
  have all:=codedInductionAll h p x base step
  let ts:Fin 0→Term:=Fin.elim0
  have q:D T Γ ((Relation.all (quantBody S 5 (.zero:PR 0) .zero (constant x) (fixedL2Code p))).compile ts):=by
    rw [quantBodyNumbered];exact all
  have d:=(computedQuantTruth (instanceRules h) 5 (Or.inl rfl) .zero .zero (constant x) (fixedL2Code p) ts (fixedL2CodeValid p ts)).mpr q
  have ds:=(fixedL2AllSat S x p .zero .zero ts).mpr d
  exact (satValue S (fixedL2Code (.all0 x p)) .zero .zero ts (.num (formCode (.all0 x p))) .zero .zero
    (constantGraphLiteral _ ts) (eqRefl _) (eqRefl _)).mp ds

#print axioms codedInductionUniform
end L2Logic.CodedOmega.Literal.L2Transfer
