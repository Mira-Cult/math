import OrdinalAnalysisAdaptersAggregate436.OpenAggregateShape

/-! Finite support of the actual open aggregate constructor shape, for
all relational orders in any universe. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation Capability.Operator
universe u

def identitySpec : DilatorSpec OrderFunctor.idFunctor.{u} where
  support :=
    { support := fun _ x=>[x]
      natural := by
        intro A B f x b
        change b∈([x].map f.embed) ↔ _
        exact List.mem_map
      range := by
        intro A B f y
        constructor
        · rintro ⟨a,ha⟩ b hb
          have he := List.mem_singleton.mp hb
          exact ⟨a,ha.trans he.symm⟩
        · intro h
          exact h y List.mem_cons_self }

  preserves := ⟨fun _ h=>h⟩

def productFunctor (F G : OrderFunctor.{u}) : OrderFunctor.{u} where
  obj A := RelationalOrder.multiplication (F.obj A) (G.obj A)
  map e := RelationalOrder.multiplicationMap (F.map e) (G.map e)
  identity := by
    intro A x
    change ((G.map (RelationalEmbedding.id A)).embed x.1,(F.map (RelationalEmbedding.id A)).embed x.2)=x
    rw [G.identity,F.identity]
    rfl
  composition := by
    intro A B C e f x
    change ((G.map (RelationalEmbedding.comp e f)).embed x.1,(F.map (RelationalEmbedding.comp e f)).embed x.2)=
      ((G.map f).embed ((G.map e).embed x.1),(F.map f).embed ((F.map e).embed x.2))
    rw [G.composition,F.composition]

def productSupport {F G : OrderFunctor.{u}} (SF : FiniteSupport F) (SG : FiniteSupport G) :
    FiniteSupport (productFunctor F G) where
  support A x := SG.support A x.1 ++ SF.support A x.2
  natural := by
    intro A B f x b
    change b∈SG.support B ((G.map f).embed x.1)++SF.support B ((F.map f).embed x.2) ↔
      ∃ a,a∈SG.support A x.1++SF.support A x.2 ∧ f.embed a=b
    rw [List.mem_append,SG.natural,SF.natural]
    constructor
    · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
      · exact ⟨a,List.mem_append.mpr (Or.inl ha),he⟩
      · exact ⟨a,List.mem_append.mpr (Or.inr ha),he⟩
    · rintro ⟨a,ha,he⟩
      rcases List.mem_append.mp ha with h|h
      · exact Or.inl ⟨a,h,he⟩
      · exact Or.inr ⟨a,h,he⟩
  range := by
    intro A B f y
    constructor
    · rintro ⟨x,rfl⟩ b hb
      change b∈SG.support B ((G.map f).embed x.1)++SF.support B ((F.map f).embed x.2) at hb
      rcases List.mem_append.mp hb with h|h
      · exact (SG.range f _).mp ⟨x.1,rfl⟩ b h
      · exact (SF.range f _).mp ⟨x.2,rfl⟩ b h
    · intro h
      obtain ⟨b,hb⟩ := (SG.range f y.1).mpr (fun x hx=>h x (List.mem_append.mpr (Or.inl hx)))
      obtain ⟨a,ha⟩ := (SF.range f y.2).mpr (fun x hx=>h x (List.mem_append.mpr (Or.inr hx)))
      exact ⟨⟨b,a⟩,Prod.ext hb ha⟩

def productSpec {F G : OrderFunctor.{u}} (SF : DilatorSpec F) (SG : DilatorSpec G) : DilatorSpec (productFunctor F G) :=
  ⟨productSupport SF.support SG.support,⟨fun A h=>RelationalOrder.multiplication_wf (SF.preserves.wf A h) (SG.preserves.wf A h)⟩⟩

def Shape.functor : Shape→OrderFunctor.{u}
  | .atom=>OrderFunctor.idFunctor
  | .zero=>OrderFunctor.constant (RelationalOrder.finite 0)
  | .one=>OrderFunctor.constant RelationalOrder.singleton
  | .add a b=>a.functor.binarySum b.functor
  | .product a b=>productFunctor a.functor b.functor
  | .exp a=>OrderFunctor.exponentWords.compose a.functor
  | .indexed f=>OrderFunctor.indexedSum RelationalOrder.natural (fun i=>(f i.down).functor)

def Shape.spec : (s : Shape) → DilatorSpec s.functor.{u}
  | .atom=>identitySpec
  | .zero=>DilatorSpec.constant (InvImage.wf (fun x : ULift (Fin 0)=>x.down.val) Nat.lt_wfRel.wf)
  | .one=>DilatorSpec.constant RelationalOrder.singleton_wf
  | .add a b=>a.spec.binarySum b.spec
  | .product a b=>productSpec a.spec b.spec
  | .exp a=>exponentDilator.compose a.spec
  | .indexed f=>DilatorSpec.indexedSum RelationalOrder.natural_wf (fun i=>(f i.down).spec)

theorem Shape.objExact (s : Shape) (X : RelationalOrder.{u}) : s.functor.obj X=s.order X := by
  induction s with
  | atom=>rfl
  | zero=>rfl
  | one=>rfl
  | add a b ia ib=>
    change RelationalOrder.indexedSum RelationalOrder.two (fun i=>(if i.down then b.functor else a.functor).obj X)=
      RelationalOrder.indexedSum RelationalOrder.two (fun i=>if i.down then b.order X else a.order X)
    congr 1
    funext i
    cases h : i.down <;> simp [ia,ib]
  | product a b ia ib=>
    change RelationalOrder.multiplication (a.functor.obj X) (b.functor.obj X)=_
    rw [ia,ib]; rfl
  | exp a ia=>
    change RelationalOrder.exponentWords (a.functor.obj X)=_
    rw [ia]; rfl
  | indexed f ih=>
    change RelationalOrder.indexedSum RelationalOrder.natural (fun i=>(f i.down).functor.obj X)=_
    change _=RelationalOrder.indexedSum RelationalOrder.natural (fun i=>(f i.down).order X)
    congr 1; funext i; exact ih i.down

/-- Exactly the independent finite rule synthesis, with one extra opaque
base variable appended to its primitive context. -/
def openRoot : Signature := ⟨[.star],primitiveContext++[I],I⟩
def openStageTerm (g b : Nat) : Option Term :=
  ((semanticAlgebra g).synth b b openRoot).map (fun p=>p.term)

theorem zipAppend {A B : Type} {R : A→B→Prop} {xs ys : List A} {as bs : List B}
    (h : Zip R xs as) (h' : Zip R ys bs) : Zip R (xs++ys) (as++bs) := by
  induction h with
  | nil=>exact h'
  | cons r _ ih=>exact .cons r ih

/-- Actual well-typed open potential evaluated at the zero baseline. -/
theorem openRootMeaning {g : Nat} (p : SemanticPotential g openRoot) :
    ∃ a A, Eval p.term ((rootPotentialEnv++[.zero])++[.plus]++primitiveEnv) a ∧ Meaning a A := by
  let ctx := rootSpecies++[Isem]
  have hc : ContextDenote rootTypes openRoot.context ctx := by
    change Zip _ (primitiveContext++[I]) (rootSpecies++[Isem])
    exact zipAppend rootContextDenote (.cons rootI .nil)
  have hz : Isem.targetOK .zero := ⟨_,.zero⟩
  have ht : TargetContext ctx (rootPotentialEnv++[.zero]) :=
    zipAppend rootTargetContext (.cons hz .nil)
  obtain ⟨a,ha,hA⟩ := p.valid rootTypes ctx (rootPotentialEnv++[.zero]) (.plus::primitiveEnv) Isem
    rfl hc rootI ht (rootRealized primitiveEnv)
  obtain ⟨A,hA⟩:=hA
  exact ⟨a,A,ha,hA⟩

def baselineEnv : List Value := (rootPotentialEnv++[.zero])++[.plus]++primitiveEnv
def parameterEnv : List Value := (rootPotentialEnv++[marker])++[.plus]++primitiveEnv

theorem rootEnvRel : EnvRel baselineEnv parameterEnv := by
  have hr : EnvRel (rootPotentialEnv++[.zero]) (rootPotentialEnv++[marker]) :=
    EnvRel.append (EnvRel.refl rootPotentialEnv) (.cons .atom .nil)
  simpa only [baselineEnv,parameterEnv,List.append_assoc] using EnvRel.append hr (EnvRel.refl ([.plus]++primitiveEnv))

/-- The shape belongs to the actual open synthesized term, and not to
some arbitrary independently picked larger operator. Its evaluation
at empty input is exactly the original closed typed meaning. -/
theorem openPotentialShapeExists {g : Nat} (p : SemanticPotential g openRoot) :
    ∃ a w A s, Eval p.term baselineEnv a ∧ Meaning a A ∧ Eval p.term parameterEnv w ∧
      ShapeMeaning w s ∧ s.order (RelationalOrder.finite 0)=A := by
  obtain ⟨a,A,ha,hA⟩:=openRootMeaning p
  obtain ⟨w,hw,hr⟩:=Run.paramForward ha (.eval rootEnvRel)
  obtain ⟨s,hs,he⟩:=Meaning.toShape hA hr
  exact ⟨a,w,A,s,ha,hA,hw,hs,he⟩

noncomputable def openPotentialShape {g : Nat} (p : SemanticPotential g openRoot) : Shape :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (openPotentialShapeExists p))))

theorem openPotentialShapeExact {g : Nat} (p : SemanticPotential g openRoot) :
    ∃ a w A,Eval p.term baselineEnv a ∧ Meaning a A ∧ Eval p.term parameterEnv w ∧
      ShapeMeaning w (openPotentialShape p) ∧ (openPotentialShape p).order (RelationalOrder.finite 0)=A :=
  ⟨_,_,_,Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (openPotentialShapeExists p))))⟩

noncomputable def stageShape (g b : Nat) : Shape :=
  match (semanticAlgebra g).synth b b openRoot with
  | none=>.zero
  | some p=>openPotentialShape p

theorem stageShapeExact {g b : Nat} {t : Term} (h : openStageTerm g b=some t) :
    ∃ w,Eval t parameterEnv w ∧ ShapeMeaning w (stageShape g b) := by
  unfold openStageTerm stageShape at *
  cases eq : (semanticAlgebra g).synth b b openRoot with
  | none=>simp [eq] at h
  | some p=>
    simp only [eq,Option.map_some,Option.some.injEq] at h ⊢
    obtain ⟨_,w,_,_,_,hw,hs,_⟩ := openPotentialShapeExact p
    exact ⟨w,h ▸ hw,hs⟩

noncomputable def stageFunctor (g b : Nat) : OrderFunctor.{u} := (stageShape g b).functor
noncomputable def stageSpec (g b : Nat) : DilatorSpec (stageFunctor.{u} g b) := (stageShape g b).spec

/-- The literal prefix aggregate, with the mathematical initial ω and
one separator after each actual open formation's value. -/
noncomputable def prefixFunctor (g n : Nat) : OrderFunctor.{u} :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum (RelationalOrder.finite (n+1))
      (fun i=>(stageFunctor g i.down.val).binarySum (OrderFunctor.constant RelationalOrder.singleton)))

noncomputable def prefixSpec (g n : Nat) : DilatorSpec (prefixFunctor.{u} g n) :=
  (DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (DilatorSpec.indexedSum (InvImage.wf (fun x : ULift (Fin (n+1))=>x.down.val) Nat.lt_wfRel.wf)
      (fun i=>(stageSpec g i.down.val).binarySum (DilatorSpec.constant RelationalOrder.singleton_wf)))

noncomputable def unionFunctor (g : Nat) : OrderFunctor.{u} :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum RelationalOrder.natural
      (fun i=>(stageFunctor g i.down).binarySum (OrderFunctor.constant RelationalOrder.singleton)))

noncomputable def unionSpec (g : Nat) : DilatorSpec (unionFunctor.{u} g) :=
  (DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (DilatorSpec.indexedSum RelationalOrder.natural_wf
      (fun i=>(stageSpec g i.down).binarySum (DilatorSpec.constant RelationalOrder.singleton_wf)))

def finiteToNat (n : Nat) : RelationalEmbedding (RelationalOrder.finite.{u} (n+1)) RelationalOrder.natural.{u} where
  embed i:=⟨i.down.val⟩
  injective _ _ h:=ULift.ext (Fin.ext (congrArg ULift.down h))
  exact _ _:=Iff.rfl

theorem finiteToNatInitial (n : Nat) : (finiteToNat.{u} n).InitialImage := by
  intro i y h
  exact ⟨⟨⟨y.down,Nat.lt_trans h i.down.isLt⟩⟩,rfl⟩

noncomputable def prefixInclusion (g n : Nat) : FunctorEmbedding (prefixFunctor.{u} g n) (unionFunctor.{u} g) :=
  FunctorEmbedding.prepend (FunctorEmbedding.reindex (finiteToNat n) (fun _=>FunctorEmbedding.id _))

theorem prefixInitial (g n : Nat) (X : RelationalOrder.{u}) : ((prefixInclusion g n).component X).InitialImage := by
  apply FunctorEmbedding.prependInitial
  exact RelationalOrder.reindexIdInitial (finiteToNat n) (fun i=>((stageFunctor g i.down).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj X) (finiteToNatInitial n)

theorem prefixExhaustive (g : Nat) (X : RelationalOrder.{u}) (x : ((unionFunctor g).obj X).Carrier) :
    ∃ n a,((prefixInclusion g n).component X).embed a=x := by
  rcases x with ⟨⟨i⟩,x⟩
  cases i
  · exact ⟨0,⟨⟨false⟩,x⟩,rfl⟩
  · rcases x with ⟨⟨n⟩,v⟩
    exact ⟨n,⟨⟨true⟩,⟨⟨⟨n,Nat.lt_succ_self n⟩⟩,v⟩⟩,rfl⟩

end NativeLongAsk.OrderSemantic.OpenAggregate
