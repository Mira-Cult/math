import PRAL2BridgeMathlib436.LiteralInductionPayload

/-! Truth of the actual induction schema follows by ordinary object
arithmetic induction on the coded satisfaction predicate. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair

theorem computedInduction {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S) (x p a b : PR m) (ts : Fin m→Term)
    (g0:D T Γ (graph (subGuard true p x zeroTermCode) ts (.num 1)))
    (gs:D T Γ (graph (subGuard true p x (succVarCode x)) ts (.num 1))) :
    D T Γ ((satCode S (inductionCode x p) a b).compile ts) := by
  let z:=subResult true p x zeroTermCode
  let s:=subResult true p x (succVarCode x)
  let q:=code2 3 p s
  obtain ⟨vp,vz⟩:=subGuardValid true p x zeroTermCode ts g0
  have vs:=(subGuardValid true p x (succVarCode x) ts gs).2
  have vq:=modelFormImpValid p s ts vp vs
  have vqAll:=modelFormAllValid 5 (Or.inl rfl) x q ts vq
  have vpAll:=modelFormAllValid 5 (Or.inl rfl) x p ts vp
  apply computedImpIntro h z _ a b ts vz (modelFormImpValid _ _ ts vqAll vpAll)
  apply introImp
  let Δ:=Γ++[(satCode S z a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  apply computedImpIntro (h.weaken E) _ _ a b ts (weaken vqAll E) (weaken vpAll E)
  apply introImp
  let J:=Δ++[(satCode S (code2 5 x q) a b).compile ts]
  have JE:∀ f∈Δ,f∈J:=fun f hf=>List.mem_append_left _ hf
  have ext:∀ f∈Γ,f∈J:=fun f hf=>JE _ (E _ hf)
  have baseSat:D T J ((satCode S z a b).compile ts):=
    weaken (hyp (List.mem_append_right _ (List.mem_singleton_self _)) : D T Δ ((satCode S z a b).compile ts)) JE
  have stepSat:D T J ((satCode S (code2 5 x q) a b).compile ts):=
    hyp (List.mem_append_right _ (List.mem_singleton_self _))
  have allStep: D T J ((Relation.all (quantBody S 5 a b x q)).compile ts):=
    (computedQuantTruth (h.weaken ext) 5 (Or.inl rfl) a b x q ts (weaken vq ext)).mp stepSat
  apply (computedQuantTruth (h.weaken ext) 5 (Or.inl rfl) a b x p ts (weaken vp ext)).mpr
  apply Relation.compileInduction (quantBody S 5 a b x p) ts
  · have zSat:D T J ((satCode S p (subAProg true x zeroTermCode a) b).compile ts):=
      (computedSubstitutionIff (h.weaken ext) true p x zeroTermCode a b ts (weaken g0 ext)).mp baseSat
    have d:D T J ((Relation.mem S (composeInputs (quantPr x p a b) (zeroArgs m))).compile ts):=
      (memConditionalEq S (subGuard true p x zeroTermCode) _ _ ts (weaken g0 ext) (fun M _ _ xs _=>zeroPayload x p a b xs)).mp zSat
    apply (Relation.memComposeInputs (quantPr x p a b) (zeroArgs m) ts (Fin.cases .zero ts) S ?_).mp d
    intro i
    refine Fin.cases (motive:=fun i=>D T J (graph (zeroArgs m i) ts (Fin.cases .zero ts i))) (eqRefl _) (fun j=>eqRefl _) i
  · intro v _ _
    let us : Fin (m+1)→Term:=Fin.cases (.var v) ts
    let K:=J++[(quantBody S 5 a b x p).compile us]
    have KJ:∀ f∈J,f∈K:=fun f hf=>List.mem_append_left _ hf
    have ex:∀ f∈Γ,f∈K:=fun f hf=>KJ _ (ext _ hf)
    let p':=shifted p;let x':=shifted x;let t':=shifted (succVarCode x)
    let a':=quantA 5 a x;let b':=quantB 5 b x
    let s':=subResult true p' x' t'
    have step0:D T K ((quantBody S 5 a b x q).compile us):=
      Relation.allCompileElim (quantBody S 5 a b x q) ts (.var v) (weaken allStep KJ)
    have e:shifted q=code2 3 p' s':=by
      unfold q s p' s' x' t'
      rw [show shifted (code2 3 p (subResult true p x (succVarCode x)))=code2 3 (shifted p) (shifted (subResult true p x (succVarCode x))) from composeInputCode2 _ _ _ _,shiftedSubResult]
    have step1:D T K ((satCode S (code2 3 p' s') a' b').compile us):=by
      change D T K ((satCode S (shifted q) a' b').compile us) at step0
      rwa [e] at step0
    have prev:D T K ((satCode S p' a' b').compile us):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
    have g:D T K (graph (subGuard true p' x' t') us (.num 1)):=
      shiftedSubGuardProof true p x (succVarCode x) ts (.var v) (weaken gs ex)
    obtain ⟨validP,validS⟩:=subGuardValid true p' x' t' us g
    have next:D T K ((satCode S s' a' b').compile us):=computedMP (h.weaken ex) p' s' a' b' us validP validS step1 prev
    have after:D T K ((satCode S p' (subAProg true x' t' a') b').compile us):=
      (computedSubstitutionIff (h.weaken ex) true p' x' t' a' b' us g).mp next
    have scope:=succScopeGuard x p a b us g
    have nextSat:D T K ((satCode S p' (succQuantA x a) b').compile us):=
      (computedScopeIff (h.weaken ex) p' (subAProg true x' t' a') b' (succQuantA x a) b' us scope).mp after
    have d:D T K ((Relation.mem S (composeInputs (quantPr x p a b) (succArgs m))).compile us):=
      (memConditionalEq S (subGuard true p' x' t') _ _ us g (fun M _ _ xs _=>succQuantPayload x p a b xs)).mp nextSat
    apply (Relation.memComposeInputs (quantPr x p a b) (succArgs m) us (Fin.cases (.succ (.var v)) ts) S ?_).mp d
    intro i
    refine Fin.cases (motive:=fun i=>D T K (graph (succArgs m i) us (Fin.cases (.succ (.var v)) ts i))) ?_ (fun j=>eqRefl _) i
    exact graphCompIntro .succ (fun _=>.proj 0) us (fun _=>.var v) _ (fun _=>eqRefl _) (eqRefl _)

#print axioms computedInduction
end L2Logic.CodedOmega.Literal.L2Transfer
