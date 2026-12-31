import PRAL2BridgeMathlib436.LiteralFormulaScopeAtomic
import L2Logic.RelationInduction
import L2Logic.ContextFormulaEquiv

/-! The internal scope-invariance proposition and its literal strong
induction interface. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def scopeClause (S : Nat) : Relation 5 :=
  .imp (.check scopeMain) (.iff (satCode S scopeP scopeA scopeB) (satCode S scopeP scopeC scopeD))

def scopePredicate (S : Nat) : Relation 1 :=
  .all (.all (.all (.all (scopeClause S))))

def scopeOne (p : Term) : Fin 1→Term := Fin.cases p Fin.elim0

theorem scopeSatLeftRead (S : Nat) (p a b c d : Term) :
    D T Γ ((satCode S scopeP scopeA scopeB).compile (scopeArgs p a b c d)) ↔ D T Γ (satAt S p a b) := by
  let ts:=scopeArgs p a b c d
  have p0:D T Γ (graph scopeP ts p):=eqRefl _
  have a0:D T Γ (graph scopeA ts a):=eqRefl _
  have b0:D T Γ (graph scopeB ts b):=eqRefl _
  exact satValue S scopeP scopeA scopeB ts p a b p0 a0 b0

theorem scopeSatRightRead (S : Nat) (p a b c d : Term) :
    D T Γ ((satCode S scopeP scopeC scopeD).compile (scopeArgs p a b c d)) ↔ D T Γ (satAt S p c d) := by
  let ts:=scopeArgs p a b c d
  have p0:D T Γ (graph scopeP ts p):=eqRefl _
  have c0:D T Γ (graph scopeC ts c):=eqRefl _
  have d0:D T Γ (graph scopeD ts d):=eqRefl _
  exact satValue S scopeP scopeC scopeD ts p c d p0 c0 d0

theorem scopeClauseRead (S : Nat) (p a b c d : Term) :
    D T Γ ((scopeClause S).compile (scopeArgs p a b c d)) ↔
      D T Γ (.imp (graph scopeMain (scopeArgs p a b c d) (.num 1)) (.iff (satAt S p a b) (satAt S p c d))) := by
  let ts:=scopeArgs p a b c d
  let G:=graph scopeMain ts (.num 1)
  let P:=(satCode S scopeP scopeA scopeB).compile ts
  let Q:=(satCode S scopeP scopeC scopeD).compile ts
  let P':=satAt S p a b
  let Q':=satAt S p c d
  change D T Γ (.imp G (.iff P Q)) ↔ D T Γ (.imp G (.iff P' Q'))
  exact impDerivabilityCongr G (.iff P Q) G (.iff P' Q') (fun _=>Iff.rfl) (fun Δ=>
    iffDerivabilityCongr P Q P' Q' (fun E=>scopeSatLeftRead (T:=T) (Γ:=E) S p a b c d) (fun E=>scopeSatRightRead (T:=T) (Γ:=E) S p a b c d))

#print axioms scopeClauseRead

theorem scopePredicateIntro (S : Nat) (p : Term)
    (h : ∀ a b c d : Term,D T (Γ++[graph scopeMain (scopeArgs p a b c d) (.num 1)])
      (.iff (satAt S p a b) (satAt S p c d))) : D T Γ ((scopePredicate S).compile (scopeOne p)) := by
  apply Relation.allFourIntro (scopeClause S) (scopeOne p)
  intro a b c d
  exact (scopeClauseRead S p a b c d).mpr (introImp (h _ _ _ _))

#print axioms scopePredicateIntro

theorem scopePredicateElim (S : Nat) (p a b c d : Term)
    (h:D T Γ ((scopePredicate S).compile (scopeOne p))) (ok:D T Γ (graph scopeMain (scopeArgs p a b c d) (.num 1))) :
    D T Γ (.iff (satAt S p a b) (satAt S p c d)) := by
  have q:=Relation.allFourElim (T:=T) (Γ:=Γ) (m:=1) (scopeClause S) (scopeOne p) a b c d h
  exact mp ((scopeClauseRead S p a b c d).mp q) ok

#print axioms scopePredicateElim

theorem scopePrefixElim (S x y z : Nat) (xy:x≠y)
    (p : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (hz : z∉boundNums ((scopePredicate S).compile (scopeOne (.var x))))
    (lt : D T Γ (.lt (.var z) (.var y))) :
    D T Γ ((scopePredicate S).compile (scopeOne (.var z))) := by
  let P:=(scopePredicate S).compile (scopeOne (.var x))
  have safe : SafeSubst0 x (.var z) P:=safeVarOfNoBind x z P hz
  have h:=all0Elim p (.var z) (show SafeSubst0 x (.var z) (.imp (.lt (.var x) (.var y)) P) from ⟨trivial,safe⟩)
  have h' : D T Γ (.imp (.lt (.var z) (.var y)) (P.subst0 x (.var z))) := by
    simpa only [L2.Form.subst0,Term.subst,ite_true,Ne.symm xy,ite_false] using h
  have k:=(Relation.compileSubstDerives (scopePredicate S) (scopeOne (.var x)) x (.var z) safe).mp (mp h' lt)
  have eq : (fun i=>(scopeOne (.var x) i).subst x (.var z))=scopeOne (.var z):=by
    funext i;exact Fin.cases (by simp [scopeOne,Term.subst]) (fun j=>Fin.elim0 j) i
  rw [eq] at k
  exact k

#print axioms scopePredicateIntro
#print axioms scopePredicateElim
#print axioms scopePrefixElim
end L2Logic.CodedOmega.Literal.L2Transfer
