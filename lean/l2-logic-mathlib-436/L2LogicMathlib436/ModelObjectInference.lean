import L2LogicMathlib436.ModelRuleInstances
import L2Logic.RelationMembership
import L2Logic.PRGraphComposeArithmetic

/-! Literal model-meaning of the implication and negation clauses,
and arbitrary-term instantiation of numeric/set quantification. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def terms3 (p a b : Term) : Fin 3→Term := consTerm p (consTerm a (consTerm b Fin.elim0))
where consTerm {n : Nat} (a : Term) (xs : Fin n→Term) : Fin (n+1)→Term := Fin.cases a xs

def terms4 (a b p q : Term) : Fin 4→Term := Fin.cases a (terms3 b p q)

def satAt (S : Nat) (p a b : Term) : L2.Form :=
    (satCode S (.proj 0 : PR 3) (.proj 1) (.proj 2)).compile (terms3 p a b)

theorem satValue {n : Nat} (S : Nat) (p a b : PR n) (ts : Fin n→Term)
    (P A B : Term) (dp : D T Γ (graph p ts P)) (da : D T Γ (graph a ts A)) (db : D T Γ (graph b ts B)) :
    D T Γ ((satCode S p a b).compile ts) ↔ D T Γ (satAt S P A B) := by
  let gs : Fin 3→PR n:=Fin.cases p (Fin.cases a (Fin.cases b Fin.elim0))
  let f : PR 3:=pair (.proj 0) (pair (.proj 1) (.proj 2))
  have eq : composeInputs f gs=pair p (pair a b):=by
    simp [f,composeInputPair,composeInputs,gs]
    rfl
  have d := Relation.memComposeInputs (T:=T) (Γ:=Γ) f gs ts (terms3 P A B) S
    (fun i=>Fin.cases dp (fun j=>Fin.cases da (fun z=>Fin.cases db (fun w=>Fin.elim0 w) z) j) i)
  rw [eq] at d
  exact d

theorem rawMP {R S : Nat} (h : InstanceRules T Γ R S) (a b p q c : Term)
    (validP : D T Γ ((formValid (.proj 2 : PR 4)).compile (terms4 a b p q)))
    (validQ : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b p q)))
    (code : D T Γ (graph (code2 3 (.proj 2 : PR 4) (.proj 3)) (terms4 a b p q) c))
    (imp : D T Γ (satAt S c a b)) (ant : D T Γ (satAt S p a b)) :
    D T Γ (satAt S q a b) := by
  let ts:=terms4 a b p q
  let H:=under T Γ
  have clause:=h.imp ts
  change D T Γ (.imp (.and ((formValid (.proj 2 : PR 4)).compile ts) ((formValid (.proj 3 : PR 4)).compile ts))
    (.iff ((satCode S (code2 3 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
      (.imp ((satCode S (.proj 2 : PR 4) (.proj 0) (.proj 1)).compile ts)
        ((satCode S (.proj 3 : PR 4) (.proj 0) (.proj 1)).compile ts)))) at clause
  have hr:=H.mp (H.iff_mp (mp clause (H.and_intro validP validQ)))
    ((satValue S (code2 3 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mpr imp)
  have result:=mp hr ((satValue S (.proj 2 : PR 4) (.proj 0) (.proj 1) ts p a b (eqRefl _) (eqRefl _) (eqRefl _)).mpr ant)
  exact (satValue S (.proj 3 : PR 4) (.proj 0) (.proj 1) ts q a b (eqRefl _) (eqRefl _) (eqRefl _)).mp result

theorem rawNegationE {R S : Nat} (h : InstanceRules T Γ R S) (a b p c : Term)
    (validP : D T Γ ((formValid (.proj 2 : PR 3)).compile (terms3 a b p)))
    (code : D T Γ (graph (code1 4 (.proj 2 : PR 3)) (terms3 a b p) c))
    (neg : D T Γ (satAt S c a b)) (pos : D T Γ (satAt S p a b)) : D T Γ L2.Form.bot := by
  let ts:=terms3 a b p
  let H:=under T Γ
  have clause:=h.neg ts
  change D T Γ (.imp ((formValid (.proj 2 : PR 3)).compile ts) (.iff
    ((satCode S (code1 4 (.proj 2 : PR 3)) (.proj 0) (.proj 1)).compile ts)
    (.neg ((satCode S (.proj 2 : PR 3) (.proj 0) (.proj 1)).compile ts)))) at clause
  have lhs:=(satValue S (code1 4 (.proj 2 : PR 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mpr neg
  have rhs:=H.mp (H.iff_mp (mp clause validP)) lhs
  have rpos:=(satValue S (.proj 2 : PR 3) (.proj 0) (.proj 1) ts p a b (eqRefl _) (eqRefl _) (eqRefl _)).mpr pos
  exact H.mp (H.mp (H.ex_falso _ _) rhs) rpos

/-- The converse implication clause, with both truth arguments read back
through the original graph compiler. -/
theorem rawImpIntro {R S : Nat} (h : InstanceRules T Γ R S) (a b p q c : Term)
    (validP : D T Γ ((formValid (.proj 2 : PR 4)).compile (terms4 a b p q)))
    (validQ : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b p q)))
    (code : D T Γ (graph (code2 3 (.proj 2 : PR 4) (.proj 3)) (terms4 a b p q) c))
    (rule : D T Γ (.imp (satAt S p a b) (satAt S q a b))) : D T Γ (satAt S c a b) := by
  let ts:=terms4 a b p q
  let H:=under T Γ
  have clause:=h.imp ts
  let P:=(satCode S (.proj 2 : PR 4) (.proj 0) (.proj 1)).compile ts
  let Q:=(satCode S (.proj 3 : PR 4) (.proj 0) (.proj 1)).compile ts
  change D T Γ (.imp (.and ((formValid (.proj 2 : PR 4)).compile ts) ((formValid (.proj 3 : PR 4)).compile ts))
    (.iff ((satCode S (code2 3 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
      (.imp P Q))) at clause
  have step : D T Γ (.imp P Q) := by
    apply introImp
    let Δ:=Γ++[P]
    have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have dp : D T Δ (satAt S p a b) := (satValue S (.proj 2 : PR 4) (.proj 0) (.proj 1) ts p a b
      (eqRefl _) (eqRefl _) (eqRefl _)).mp (hyp (by simp [Δ,P]))
    exact (satValue S (.proj 3 : PR 4) (.proj 0) (.proj 1) ts q a b
      (eqRefl _) (eqRefl _) (eqRefl _)).mpr (mp (weaken rule ext) dp)
  exact (satValue S (code2 3 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mp
    (mp (H.iff_mpr (mp clause (H.and_intro validP validQ))) step)

theorem rawNegIntro {R S : Nat} (h : InstanceRules T Γ R S) (a b p c : Term)
    (validP : D T Γ ((formValid (.proj 2 : PR 3)).compile (terms3 a b p)))
    (code : D T Γ (graph (code1 4 (.proj 2 : PR 3)) (terms3 a b p) c))
    (rule : D T Γ (.neg (satAt S p a b))) : D T Γ (satAt S c a b) := by
  let ts:=terms3 a b p
  let H:=under T Γ
  let P:=(satCode S (.proj 2 : PR 3) (.proj 0) (.proj 1)).compile ts
  have clause:=h.neg ts
  change D T Γ (.imp ((formValid (.proj 2 : PR 3)).compile ts) (.iff
    ((satCode S (code1 4 (.proj 2 : PR 3)) (.proj 0) (.proj 1)).compile ts)
    (.neg P))) at clause
  have step : D T Γ (.imp P (satAt S p a b)) := by
    apply introImp
    exact (satValue S (.proj 2 : PR 3) (.proj 0) (.proj 1) ts p a b
      (eqRefl _) (eqRefl _) (eqRefl _)).mp (hyp (by simp [P]))
  have neg := mp (H.contrapos step) rule
  exact (satValue S (code1 4 (.proj 2 : PR 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mp
    (mp (H.iff_mpr (mp clause validP)) neg)

#print axioms rawImpIntro
#print axioms rawNegIntro
#print axioms satValue
#print axioms rawMP
#print axioms rawNegationE
end L2Logic.Arithmetized
