import PRAL2BridgeMathlib436.LiteralProofChildTransport

/-! Truth preservation of the original numerical proof-step rules.
These are literal target-calculus derivations; child truth is an
explicit induction argument, not an assumed soundness theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open LogicCommon.Hilbert
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem eqTestGraph {k : Nat} (f g : PR k) (ts : Fin k→Term) (x : Term)
    (h : D T Γ (graph (isEqPR f g) ts (.num 1))) :
    D T Γ (graph f ts x) ↔ D T Γ (graph g ts x) := by
  apply graphConditionalEquality (isEqPR f g) f g _ ts x h
  intro M _ _ xs e
  rw [isEqPRModel] at e
  by_contra no
  let _ := Classical.propDecidable
  rw [ite_eq_right no] at e
  exact Equations.nz Z e.symm

theorem rawMPTruth {R S : Nat} (h : InstanceRules T Γ R S)
    (e n a b c : Term) (ok : D T Γ (graph bodyAccepted (args2 e n) (.num 1)))
    (ht : D T Γ (graph (bodyTag 2) (args2 e n) (.num 1)))
    (dc : D T Γ (graph bodyConclusion (args2 e n) c))
    (child : ∀ Δ, (∀ q∈Γ,q∈Δ) → ∀ i, i=2∨i=3 → ∀ z,
      D T Δ (graph (childConclusion i) (args2 e n) z) → D T Δ (satAt S z a b)) :
    D T Γ (satAt S c a b) := by
  let ts:=args2 e n
  let gs : Fin 3→PR 2 := Fin.cases (bodyArg 0) (Fin.cases (bodyArg 1) (Fin.cases mpLeftFormula Fin.elim0))
  apply withGraphValues gs ts _
  intro Δ zs ext ds
  let p:=zs 0
  let q:=zs 1
  let v:=zs 2
  have dp:D T Δ (graph (bodyArg 0) ts p):=ds 0
  have dq:D T Δ (graph (bodyArg 1) ts q):=ds 1
  have dv:D T Δ (graph mpLeftFormula ts v):=ds 2
  have facts:=mpFacts ts (weaken ok ext) (weaken ht ext)
  have d1 : D T Δ (graph (childConclusion 2) ts v) :=
    (eqTestGraph _ _ ts v facts.leftMatches).mpr dv
  have d2 : D T Δ (graph (childConclusion 3) ts p) :=
    (eqTestGraph _ _ ts p facts.rightMatches).mpr dp
  have vp := formulaGuardValue (bodyArg 0) ts p facts.antecedentValid dp
  have vq := formulaGuardValue (bodyArg 1) ts q facts.conclusionValid dq
  have ap : D T Δ ((formValid (.proj 2 : PR 4)).compile (terms4 a b p q)) :=
    (formValidValue (.proj 2) (terms4 a b p q) p (eqRefl _)).mpr vp
  have aq : D T Δ ((formValid (.proj 3 : PR 4)).compile (terms4 a b p q)) :=
    (formValidValue (.proj 3) (terms4 a b p q) q (eqRefl _)).mpr vq
  have g : D T Δ (graph (code2 3 (.proj 2 : PR 4) (.proj 3)) (terms4 a b p q) v) :=
    (tagPairValue 3 (bodyArg 0) (bodyArg 1) ts p q v a b dp dq).mp dv
  have sat : D T Δ (satAt S q a b) :=
    rawMP (h.weaken ext) a b p q v ap aq g
      (child Δ ext 2 (Or.inl rfl) v d1) (child Δ ext 3 (Or.inr rfl) p d2)
  have eq : D T Δ (.eq c q):=isEqValues bodyConclusion (bodyArg 1) ts c q facts.conclusionMatches (weaken dc ext) dq
  exact (satFormulaValueEq S c q a b eq).mpr sat

theorem rawExtraTruth (S : Nat) (e n a b c : Term)
    (ok : D T Γ (graph bodyAccepted (args2 e n) (.num 1)))
    (ht : D T Γ (graph (bodyTag 1) (args2 e n) (.num 1)))
    (dc : D T Γ (graph bodyConclusion (args2 e n) c))
    (extra : D T Γ (satAt S e a b)) :
    D T Γ (satAt S c a b) := by
  have h:=(extraFacts (args2 e n) ok ht).1
  have eq : D T Γ (.eq c e):=isEqValues bodyConclusion (.proj 0) (args2 e n) c e h dc (eqRefl _)
  exact (satFormulaValueEq S c e a b eq).mpr extra

#print axioms rawMPTruth
#print axioms rawExtraTruth

theorem rawGenTruth {R S : Nat} (h : InstanceRules T Γ R S) (t : Nat) (tag:t=3∨t=4)
    (e n a b c : Term) (ok : D T Γ (graph bodyAccepted (args2 e n) (.num 1)))
    (ht : D T Γ (graph (bodyTag t) (args2 e n) (.num 1)))
    (dc : D T Γ (graph bodyConclusion (args2 e n) c))
    (child : ∀ Δ, (∀ q∈Γ,q∈Δ) → ∀ z,
      D T Δ (graph (childConclusion 2) (args2 e n) z) → ∀ u v : Term,D T Δ (satAt S z u v)) :
    D T Γ (satAt S c a b) := by
  let ts:=args2 e n
  let gs : Fin 2→PR 2:=Fin.cases (bodyArg 0) (Fin.cases (bodyArg 1) Fin.elim0)
  apply withGraphValues gs ts _
  intro Δ zs ext ds
  let x:=zs 0
  let p:=zs 1
  have dx : D T Δ (graph (bodyArg 0) ts x):=ds 0
  have dp : D T Δ (graph (bodyArg 1) ts p):=ds 1
  have facts:=genFacts t tag ts (weaken ok ext) (weaken ht ext)
  have gc : D T Δ (graph (childConclusion 2) ts p):=(eqTestGraph _ _ ts p facts.childMatches).mpr dp
  have vp:=formulaGuardValue (bodyArg 1) ts p facts.formulaValid dp
  have valid : D T Δ ((formValid (.proj 3 : PR 4)).compile (terms4 a b x p)) :=
    (formValidValue (.proj 3) (terms4 a b x p) p (eqRefl _)).mpr vp
  have g : D T Δ (graph (code2 (t+2) (.proj 2 : PR 4) (.proj 3)) (terms4 a b x p) c) := by
    exact (tagPairValue (t+2) (bodyArg 0) (bodyArg 1) ts x p c a b dx dp).mp
      ((eqTestGraph _ _ ts c facts.conclusionMatches).mp (weaken dc ext))
  rcases tag with rfl|rfl
  · apply rawAll0Intro (h.weaken ext) a b x p c valid g
    intro y _
    let args : Fin 5→Term:=Fin.cases (.var y) (terms4 a b x p)
    let update:=L2Logic.Arithmetized.push (.proj 3 : PR 5) (.proj 0) (.proj 1)
    apply withGraphValue update args _ []
    intro u _ du
    let E:=Δ++[graph update args (.var u)]
    have ext2 : ∀ q∈Δ,q∈E:=fun q h=>List.mem_append_left _ h
    exact (satValue S (.proj 4) update (.proj 2) args p (.var u) b (eqRefl _) du (eqRefl _)).mpr
      (child E (fun q h=>ext2 _ (ext _ h)) p (weaken gc ext2) (.var u) b)
  · apply rawAll1Intro (h.weaken ext) a b x p c valid g
    intro y _
    let args : Fin 5→Term:=Fin.cases (.var y) (terms4 a b x p)
    let update:=L2Logic.Arithmetized.push (.proj 3 : PR 5) (.proj 0) (.proj 2)
    apply withGraphValue update args _ []
    intro u _ du
    let E:=Δ++[graph update args (.var u)]
    have ext2 : ∀ q∈Δ,q∈E:=fun q h=>List.mem_append_left _ h
    exact (satValue S (.proj 4) (.proj 1) update args p a (.var u) (eqRefl _) (eqRefl _) du).mpr
      (child E (fun q h=>ext2 _ (ext _ h)) p (weaken gc ext2) a (.var u))

#print axioms rawGenTruth

end L2Logic.CodedOmega.Literal.L2Transfer
