import OrdinalAnalysisAdaptersAggregate436.RootPrimitives
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation

theorem rootSourceContext : SourceContext rootSpecies primitiveEnv :=
  rootRelated.source rootContextDenote (rootRealized [])

theorem rootTargetContext : TargetContext rootSpecies rootPotentialEnv :=
  rootRelated.target rootContextDenote (rootRealized [])

theorem sourceRunMeaning {g : Nat} (t : SemanticSource g root) :
    ∃ a A, Eval t.term primitiveEnv a ∧ Meaning a A := by
  obtain ⟨a,ha,hA⟩ := t.valid rootTypes rootSpecies primitiveEnv [.plus] Isem
    rfl rootContextDenote rootI rootSourceContext (rootRealized [])
  obtain ⟨A,hA⟩ := hA
  exact ⟨a,A,ha,hA⟩

theorem potentialRunMeaning {g : Nat} (p : SemanticPotential g root) :
    ∃ a A, Eval p.term (rootPotentialEnv++[.plus]++primitiveEnv) a ∧ Meaning a A := by
  obtain ⟨a,ha,hA⟩ := p.valid rootTypes rootSpecies rootPotentialEnv (.plus::primitiveEnv) Isem
    rfl rootContextDenote rootI rootTargetContext (rootRealized primitiveEnv)
  obtain ⟨A,hA⟩ := hA
  exact ⟨a,A,ha,hA⟩

noncomputable def sourceValue {g : Nat} (t : SemanticSource g root) : Value :=
  Classical.choose (sourceRunMeaning t)

noncomputable def sourceOrder {g : Nat} (t : SemanticSource g root) : RelationalOrder.{0} :=
  Classical.choose (Classical.choose_spec (sourceRunMeaning t))

noncomputable def potentialValue {g : Nat} (p : SemanticPotential g root) : Value :=
  Classical.choose (potentialRunMeaning p)

noncomputable def potentialOrder {g : Nat} (p : SemanticPotential g root) : RelationalOrder.{0} :=
  Classical.choose (Classical.choose_spec (potentialRunMeaning p))

theorem sourceEval {g : Nat} (t : SemanticSource g root) : Eval t.term primitiveEnv (sourceValue t) :=
  (Classical.choose_spec (Classical.choose_spec (sourceRunMeaning t))).1

theorem sourceMeaning {g : Nat} (t : SemanticSource g root) : Meaning (sourceValue t) (sourceOrder t) :=
  (Classical.choose_spec (Classical.choose_spec (sourceRunMeaning t))).2

theorem potentialEval {g : Nat} (p : SemanticPotential g root) :
    Eval p.term (rootPotentialEnv++[.plus]++primitiveEnv) (potentialValue p) :=
  (Classical.choose_spec (Classical.choose_spec (potentialRunMeaning p))).1

theorem potentialMeaning {g : Nat} (p : SemanticPotential g root) :
    Meaning (potentialValue p) (potentialOrder p) :=
  (Classical.choose_spec (Classical.choose_spec (potentialRunMeaning p))).2

theorem rootEmbedding {g : Nat} (t : SemanticSource g root) (p : SemanticPotential g root)
    (h : Majorizes root t.term p.term) :
    Nonempty (RelationalEmbedding (sourceOrder t) (potentialOrder p)) := by
  obtain ⟨a,b,ha,hb,hr⟩ := h rootTypes rootSpecies primitiveEnv rootPotentialEnv (.plus::primitiveEnv) Isem
    rfl rootContextDenote rootI rootRelated (rootRealized primitiveEnv)
  have ea := Run.unique ha (sourceEval t)
  have eb := Run.unique hb (potentialEval p)
  rw [ea,eb] at hr
  exact groundRelExact hr (sourceMeaning t) (potentialMeaning p)

theorem everyOrderEmbeds {g : Nat} (t : Aggregate.Tree (formation g) root) :
    ∃ b p, (semanticAlgebra g).synth b b root = some p ∧
      Nonempty (RelationalEmbedding (sourceOrder ((semanticAlgebra g).evaluateTree t)) (potentialOrder p)) := by
  obtain ⟨b,p,hp,h⟩ := everyFormationMajorized t
  exact ⟨b,p,hp,rootEmbedding _ _ h⟩

noncomputable def generation (g : Nat) :
    Capability.Notation.AggregateOperatorGeneration (semanticAlgebra g) root
      (Aggregate.Tree (formation g) root) (semanticAlgebra g).evaluateTree sourceOrder potentialOrder where
  locate := Aggregate.Algebra.chooseStage (poolCoverage g)
  evaluation := (semanticAlgebra g).chooseStage_eval (poolCoverage g)
  embedding _ _ h := Classical.choice (rootEmbedding _ _ h.down)

theorem sourceOrderWF {g : Nat} (t : SemanticSource g root) : WellFounded (sourceOrder t).lt :=
  (sourceMeaning t).wf

theorem potentialOrderWF {g : Nat} (p : SemanticPotential g root) : WellFounded (potentialOrder p).lt :=
  (potentialMeaning p).wf

theorem stageOrderWF (g b : Nat) :
    WellFounded (Aggregate.stageOrder (semanticAlgebra g) root potentialOrder b).lt := by
  unfold Aggregate.stageOrder
  cases e : (semanticAlgebra g).synth b b root with
  | none => exact InvImage.wf (fun x : ULift (Fin 0)=>x.down.val) Nat.lt_wfRel.wf
  | some p => exact potentialOrderWF p

theorem withSeparatorWF (R : RelationalOrder.{0}) (h : WellFounded R.lt) :
    WellFounded (Aggregate.withSeparator R).lt := by
  apply RelationalOrder.indexedSum_wf RelationalOrder.two_wf
  intro i
  cases h' : i.down
  · simpa [h'] using h
  · simpa [h'] using RelationalOrder.singleton_wf

noncomputable def fullOrder (g : Nat) : RelationalOrder.{0} :=
  Aggregate.full (semanticAlgebra g) root potentialOrder

theorem fullWF (g : Nat) : WellFounded (fullOrder g).lt :=
  RelationalOrder.indexedSum_wf RelationalOrder.natural_wf
    (fun i=>withSeparatorWF _ (stageOrderWF g i.down))

noncomputable def intoFull (g : Nat) (t : Aggregate.Tree (formation g) root) :
    RelationalEmbedding (sourceOrder ((semanticAlgebra g).evaluateTree t)) (fullOrder g) :=
  (generation g).intoFull t

theorem fullInitialCuts (g : Nat) :
    Capability.Notation.InitialSegmentExhaustion
      (Aggregate.order (semanticAlgebra g) root potentialOrder)
      (Aggregate.cutoff (semanticAlgebra g) root potentialOrder) :=
  Aggregate.initialCuts (semanticAlgebra g) root potentialOrder

/-- An ordinary executable wrapper. It binds the seven synthesized
context entries by seven ordinary applications, in reverse de Bruijn
order, including the pure sum adapter. The body is the exact computed
potential term. No interpretation oracle appears in this syntax. -/
def binaryI : Ty := .arr I (.arr I I)
def unaryI : Ty := .arr I I
def sumI : Ty := potential (.arr (.arr CN I) I)

def ordinaryWrap (t : Term) : Term :=
  .app (.app (.app (.app (.app (.app (.app
    (.lam binaryI (.lam sumI (.lam unaryI (.lam binaryI (.lam binaryI (.lam I (.lam I t)))))))
    (.var 2)) sumPotential) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)

theorem ordinaryWrapEval {t : Term} {v : Value}
    (h : Eval t (rootPotentialEnv++[.plus]++primitiveEnv) v) :
    Eval (ordinaryWrap t) primitiveEnv v :=
  .app (.app (.app (.app (.app (.app (.app (.lam _ _ _) (.var rfl) (.closure (.lam _ _ _)))
    rootSumPotentialEval (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure (.lam _ _ _)))
    (.var rfl) (.closure h)

theorem termRenId (t : Term) : t.ren id = t := by
  induction t with
  | var => rfl
  | lam a b ih =>
    have eq : upRen id = id := by funext i; cases i <;> rfl
    simp [Term.ren,eq,ih]
  | app f a iff ia => simp [Term.ren,iff,ia]
  | gen k b ih => simp [Term.ren,ih]
  | spec f a ih => simp [Term.ren,ih]
  | ask f ih => simp [Term.ren,ih]

theorem ordinaryWrapTyped {t : Term}
    (h : Typed [.star] (targetContext root) t I) :
    Typed [.star] primitiveContext (ordinaryWrap t) I := by
  have h' : Typed [.star] (targetContext root ++ primitiveContext) t I := by
    have q := typedRen h id (Γ':=targetContext root ++ primitiveContext)
      (by intro i A hi
          have hlt : i<(targetContext root).length := (List.getElem?_eq_some_iff.mp hi).choose
          simpa [List.getElem?_append_left hlt] using hi)
    -- identity term renaming is definitional up to the standard law
    simpa [termRenId] using q
  have kI : Kinded [.star] I .star := .var rfl
  have kB : Kinded [.star] binaryI .star := .arr kI (.arr kI kI)
  have kU : Kinded [.star] unaryI .star := .arr kI kI
  have kS : Kinded [.star] sumI .star := potentialKinded (.arr (.arr (cnKinded _) kI) kI)
  exact .app (.app (.app (.app (.app (.app (.app
    (.lam kB (.lam kS (.lam kU (.lam kB (.lam kB (.lam kI (.lam kI h')))))))
    (.var rfl)) sumPotentialTyped) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)

theorem ordinaryWrapPure {t : Term} (h : Pure t) : Pure (ordinaryWrap t) :=
  .app (.app (.app (.app (.app (.app (.app
    (.lam (.lam (.lam (.lam (.lam (.lam (.lam h)))))))
    (.var _)) sumPotentialPure) (.var _)) (.var _)) (.var _)) (.var _)) (.var _)

def ordinarySemanticStage (g b : Nat) : Option Term :=
  (semanticStageTerm g b).map ordinaryWrap

theorem ordinarySemanticStageMeaning {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ordinarySemanticStage g b=some (ordinaryWrap p.term) ∧
      Eval (ordinaryWrap p.term) primitiveEnv (potentialValue p) ∧
      Meaning (potentialValue p) (potentialOrder p) := by
  refine ⟨?_,ordinaryWrapEval (potentialEval p),potentialMeaning p⟩
  rw [ordinarySemanticStage,semanticStageTerm,h]
  rfl

#print axioms ordinaryWrapEval
#print axioms ordinaryWrapTyped
#print axioms ordinarySemanticStageMeaning
#print axioms fullWF
#print axioms intoFull
#print axioms fullInitialCuts
#print axioms sourceOrderWF
#print axioms potentialOrderWF
#print axioms everyOrderEmbeds
#print axioms generation
end NativeLongAsk.OrderSemantic