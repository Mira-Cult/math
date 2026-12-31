import PRAL2BridgeMathlib436.LiteralSubstitutionGuard
import PRAL2BridgeMathlib436.LiteralFormulaScopeComputed
import L2Logic.ContextFormulaEquiv

/-! The actual internal semantic substitution assertion, quantified on
raw input formulas, variables, terms and assignment words. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair
local notation "push" => L2Logic.Arithmetized.push

def subResult {m : Nat} (num : Bool) (p x t : PR m) := two (subPR num) (pair x t) p
def subAProg {m : Nat} (num : Bool) (x t a : PR m) := if num then push x (termEvalPR a t) a else a
def subBProg {m : Nat} (num : Bool) (x t b : PR m) := if num then b else push x (lookupPR b t) b

def subP : PR 5:=.proj 4
def subX : PR 5:=.proj 3
def subT : PR 5:=.proj 2
def subA : PR 5:=.proj 1
def subB : PR 5:=.proj 0

def subClause (S : Nat) (num : Bool) : Relation 5 :=
  .imp (.check (subGuard num subP subX subT))
    (.iff (satCode S (subResult num subP subX subT) subA subB)
      (satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)))
def subPredicate (S : Nat) (num : Bool) : Relation 1 :=
  .all (.all (.all (.all (subClause S num))))

def subArgs (p x t a b : Term) : Fin 5→Term := scopeArgs p x t a b
def subPrograms {m : Nat} (p x t a b : PR m) : Fin 5→PR m := scopePrograms p x t a b

theorem subPredicateIntro (S : Nat) (num : Bool) (p : Term)
    (h:∀ x t a b : Term,D T (Γ++[graph (subGuard num subP subX subT) (subArgs p x t a b) (.num 1)])
      (.iff ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs p x t a b))
        ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs p x t a b)))) :
    D T Γ ((subPredicate S num).compile (scopeOne p)) := by
  apply Relation.allFourIntro (subClause S num) (scopeOne p)
  intro x t a b
  exact introImp (h x t a b)

theorem subPredicateElim (S : Nat) (num : Bool) (p x t a b : Term)
    (h:D T Γ ((subPredicate S num).compile (scopeOne p)))
    (ok:D T Γ (graph (subGuard num subP subX subT) (subArgs p x t a b) (.num 1))) :
    D T Γ (.iff ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs p x t a b))
      ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs p x t a b))) :=
  mp (Relation.allFourElim (T:=T) (Γ:=Γ) (m:=1) (subClause S num) (scopeOne p) x t a b h) ok

theorem subPrefixElim (S : Nat) (num : Bool) (x y z : Nat) (xy:x≠y)
    (p : D T Γ (indPrefix x y ((subPredicate S num).compile (scopeOne (.var x)))))
    (hz : z∉boundNums ((subPredicate S num).compile (scopeOne (.var x))))
    (lt : D T Γ (.lt (.var z) (.var y))) :
    D T Γ ((subPredicate S num).compile (scopeOne (.var z))) := by
  let P:=(subPredicate S num).compile (scopeOne (.var x))
  have safe : SafeSubst0 x (.var z) P:=safeVarOfNoBind x z P hz
  have h:=all0Elim p (.var z) (show SafeSubst0 x (.var z) (.imp (.lt (.var x) (.var y)) P) from ⟨trivial,safe⟩)
  have h' : D T Γ (.imp (.lt (.var z) (.var y)) (P.subst0 x (.var z))) := by
    simpa only [L2.Form.subst0,Term.subst,ite_true,Ne.symm xy,ite_false] using h
  have k:=(Relation.compileSubstDerives (subPredicate S num) (scopeOne (.var x)) x (.var z) safe).mp (mp h' lt)
  have eq : (fun i=>(scopeOne (.var x) i).subst x (.var z))=scopeOne (.var z):=by
    funext i;exact Fin.cases (by simp [scopeOne,Term.subst]) (fun j=>Fin.elim0 j) i
  rw [eq] at k
  exact k

theorem subGuardValue {m : Nat} (num : Bool) (p x t a b : PR m) (ts : Fin m→Term)
    (pv xv tv av bv : Term) (dp:D T Γ (graph p ts pv)) (dx:D T Γ (graph x ts xv)) (dt:D T Γ (graph t ts tv))
    (da:D T Γ (graph a ts av)) (db:D T Γ (graph b ts bv)) :
    D T Γ (graph (subGuard num p x t) ts (.num 1)) ↔
      D T Γ (graph (subGuard num subP subX subT) (subArgs pv xv tv av bv) (.num 1)) := by
  let f:=subGuard num subP subX subT
  let gs:=subPrograms p x t a b
  have law : ∀ (M : Type) [Ops M] [Model M], ∀ xs : Fin m→M, eval (.comp f gs) xs=O ↔ eval (subGuard num p x t) xs=O := by
    intro M _ _ xs
    rw [Equations.comp]
    simp only [f]
    rw [subGuardIff,subGuardIff]
    simp only [subP,subX,subT,Equations.proj];rfl
  have read:=graphCompValues f gs ts (subArgs pv xv tv av bv) (.num 1) (fun i=>
    Fin.cases db (fun j=>Fin.cases da (fun k=>Fin.cases dt (fun l=>Fin.cases dx (fun n=>Fin.cases dp (fun z=>Fin.elim0 z) n) l) k) j) i)
  constructor
  · intro h
    exact read.mp (graphFromModelPredicateImp _ _ (fun M _ _ xs=>(law M xs).mpr) ts h)
  · intro h
    exact graphFromModelPredicateImp _ _ (fun M _ _ xs=>(law M xs).mp) ts (read.mpr h)

theorem composeSubResult {m : Nat} (num : Bool) (p x t a b : PR m) :
    composeInputs (subResult num subP subX subT) (subPrograms p x t a b)=subResult num p x t := by
  simp only [subResult,composeInputTwo,composeInputPair,subP,subX,subT,composeInputs];rfl

theorem composeSubA {m : Nat} (num : Bool) (p x t a b : PR m) :
    composeInputs (subAProg num subX subT subA) (subPrograms p x t a b)=subAProg num x t a := by
  cases num <;> simp only [subAProg,Bool.false_eq_true,ite_false,ite_true,L2Logic.Arithmetized.push,inc,termEvalPR,composeInputOne,composeInputTwo,composeInputPair,composeInputs,subX,subT,subA] <;> rfl

theorem composeSubB {m : Nat} (num : Bool) (p x t a b : PR m) :
    composeInputs (subBProg num subX subT subB) (subPrograms p x t a b)=subBProg num x t b := by
  cases num <;> simp only [subBProg,Bool.false_eq_true,ite_false,ite_true,L2Logic.Arithmetized.push,inc,lookupPR,composeInputOne,composeInputTwo,composeInputPair,composeInputs,subX,subT,subB] <;> rfl

theorem subReadLeft {m : Nat} (S : Nat) (num : Bool) (p x t a b : PR m) (ts : Fin m→Term)
    (zs : Fin 5→Term) (ds:∀ i,D T Γ (graph (subPrograms p x t a b i) ts (zs i))) :
    D T Γ ((satCode S (subResult num p x t) a b).compile ts) ↔
      D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile zs) := by
  let f := pair (subResult num subP subX subT) (pair subA subB)
  have e:composeInputs f (subPrograms p x t a b)=pair (subResult num p x t) (pair a b):=by
    rw [show f=pair (subResult num subP subX subT) (pair subA subB) from rfl,composeInputPair,composeInputPair,composeSubResult];rfl
  have r:=Relation.memComposeInputs f (subPrograms p x t a b) ts zs S ds
  rw [e] at r
  exact r

theorem subReadRight {m : Nat} (S : Nat) (num : Bool) (p x t a b : PR m) (ts : Fin m→Term)
    (zs : Fin 5→Term) (ds:∀ i,D T Γ (graph (subPrograms p x t a b i) ts (zs i))) :
    D T Γ ((satCode S p (subAProg num x t a) (subBProg num x t b)).compile ts) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile zs) := by
  let f := pair subP (pair (subAProg num subX subT subA) (subBProg num subX subT subB))
  have e:composeInputs f (subPrograms p x t a b)=pair p (pair (subAProg num x t a) (subBProg num x t b)):=by
    rw [show f=pair subP (pair (subAProg num subX subT subA) (subBProg num subX subT subB)) from rfl,
      composeInputPair,composeInputPair,composeSubA,composeSubB];rfl
  have r:=Relation.memComposeInputs f (subPrograms p x t a b) ts zs S ds
  rw [e] at r
  exact r

#print axioms subPredicateIntro
#print axioms subPrefixElim
#print axioms subGuardValue
#print axioms subReadRight
end L2Logic.CodedOmega.Literal.L2Transfer
