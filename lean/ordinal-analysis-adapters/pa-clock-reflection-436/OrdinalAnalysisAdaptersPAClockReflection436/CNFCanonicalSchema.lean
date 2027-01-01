import OrdinalAnalysisAdaptersPAClockReflection436.CNFDynamicStep
import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroSubst

/-! Canonical direct-argument schematic TI formulas, with literal
predicate insertion rather than re-compiled PR compositions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace BeeperPA.Ordinal.Coding.Model.Canonical
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding.Model
open L2Logic.PredicateMacro
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def v {n : Nat} (i : Fin n) : Arg n := .var i
def duo {n : Nat} (a b : Arg n) : Fin 2→Arg n := Fin.cases a (Fin.cases b Fin.elim0)
def trio {n : Nat} (a b c : Arg n) : Fin 3→Arg n := Fin.cases a (duo b c)
def dom {n : Nat} (k a : Arg n) : Macro n := .check domainCode (duo k a)
def lt {n : Nat} (a b : Arg n) : Macro n := .check rawLess (duo a b)
def snocCheck : PR 3 := eqIf (snocR (.proj 0) (.proj 1)) (.proj 2) (constant 1) .zero
def snoc {n : Nat} (p e q : Arg n) : Macro n := .check snocCheck (trio p e q)

/-- [p,k]; quantified [a,p,k]. -/
def below : Macro 2 := .all (.imp (dom (v 2) (v 0)) (.imp (lt (v 0) (v 1)) (.mem (v 0))))
/-- [e,k]; quantified [q,p,e,k]. -/
def jump : Macro 2 := .all (.all
  (.imp (snoc (v 1) (v 2) (v 0))
    (.imp (dom (v 3) (v 1))
      (.imp (dom (v 3) (v 0))
        (.imp (subst below (duo (v 1) (v 3))) (subst below (duo (v 0) (v 3))))))))
/-- [k]; quantified [a,k]. -/
def prog : Macro 1 := .all (.imp (dom (v 1) (v 0)) (.imp (subst below (duo (v 0) (v 1))) (.mem (v 0))))
def all : Macro 1 := .all (.imp (dom (v 1) (v 0)) (.mem (v 0)))
def ti : Macro 1 := .imp prog all

omit [Aperture.PRA.Model M] in theorem domExact (B : M→Prop) {n : Nat} (k a : Arg n) (xs : Fin n→M) :
    holds B (dom k a) xs ↔ domainM (k.val xs) (a.val xs)=O := by
  change Aperture.PRA.eval domainCode (fun i=>(duo k a i).val xs)=O ↔ _
  have e : (fun i=>(duo k a i).val xs)=push (k.val xs) (push (a.val xs) Fin.elim0) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [e];rfl

omit [Aperture.PRA.Model M] in theorem ltExact (B : M→Prop) {n : Nat} (a b : Arg n) (xs : Fin n→M) :
    holds B (lt a b) xs ↔ lessM (a.val xs) (b.val xs)=O := by
  change Aperture.PRA.eval rawLess (fun i=>(duo a b i).val xs)=O ↔ _
  have e : (fun i=>(duo a b i).val xs)=push (a.val xs) (push (b.val xs) Fin.elim0) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [e];rfl

theorem snocExactM (B : M→Prop) {n : Nat} (p e q : Arg n) (xs : Fin n→M) :
    holds B (snoc p e q) xs ↔ appendM (p.val xs) (consN (e.val xs) Z)=q.val xs := by
  change Aperture.PRA.eval snocCheck (fun i=>(trio p e q i).val xs)=O ↔ _
  have x : (fun i=>(trio p e q i).val xs)=push (p.val xs) (push (e.val xs) (push (q.val xs) Fin.elim0)) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>z.elim0) k) j) i
  rw [x,snocCheck,eqIfE',BeeperPA.Ordinal.Coding.Model.snocExact,Equations.proj,Equations.proj,Equations.proj,constE,Equations.zero]
  change (if appendM (p.val xs) (consN (e.val xs) Z)=q.val xs then O else Z)=O ↔ _
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]

theorem belowExactM (B : M→Prop) (p k : M) :
    holds B below (Fin.cases p (Fin.cases k Fin.elim0)) ↔ BelowD k B p := by
  change (∀ a,holds B (dom (v 2) (v 0)) _ → holds B (lt (v 0) (v 1)) _ → B a) ↔ _
  simp only [domExact,ltExact]
  rfl

theorem belowAtM (B : M→Prop) {n : Nat} (p k : Arg n) (xs : Fin n→M) :
    holds B (subst below (duo p k)) xs ↔ BelowD (k.val xs) B (p.val xs) := by
  rw [holdsSub]
  have eq : (fun i=>(duo p k i).val xs)=Fin.cases (p.val xs) (Fin.cases (k.val xs) Fin.elim0) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [eq,belowExactM]

theorem jumpExactM (B : M→Prop) (e k : M) :
    holds B jump (Fin.cases e (Fin.cases k Fin.elim0)) ↔ JumpD k B e := by
  simp only [jump,holds,snocExactM,domExact,belowAtM,v,Arg.val]
  change (∀ p q,appendM p (consN e Z)=q→domainM k p=O→domainM k q=O→BelowD k B p→BelowD k B q) ↔ _
  constructor
  · intro h p hp hq hb
    exact h p _ rfl hp hq hb
  · intro h p q eq hp hq hb
    rw [←eq] at hq ⊢
    exact h p hp hq hb

theorem progExactM (B : M→Prop) (k : M) :
    holds B prog (Fin.cases k Fin.elim0) ↔ ProgressiveD k B := by
  simp only [prog,holds,domExact,belowAtM,v,Arg.val]
  rfl

theorem allExactM (B : M→Prop) (k : M) :
    holds B all (Fin.cases k Fin.elim0) ↔ ∀ a,domainM k a=O→B a := by
  simp only [all,holds,domExact,v,Arg.val]
  rfl

theorem tiExactM (B : M→Prop) (k : M) :
    holds B ti (Fin.cases k Fin.elim0) ↔ (ProgressiveD k B→∀ a,domainM k a=O→B a) := by
  unfold ti;rw [holds,progExactM,allExactM]

def base : Macro 0 := subst ti (fun _=>.zero)
def step : Macro 0 := .all (.imp (insert jump ti (fun _=>.succ (v 0))) (subst ti (fun _=>.succ (v 0))))

theorem baseModel (B : M→Prop) : holds B base Fin.elim0 := by
  rw [base,holdsSub]
  have eq : (fun _ : Fin 1=>Arg.val (.zero:Arg 0) (Fin.elim0:Fin 0→M))=Fin.cases Z Fin.elim0 := by
    funext i;exact Fin.cases rfl (fun z=>z.elim0) i
  rw [eq,tiExactM]
  intro h a ha
  apply h a ha
  intro b hb lt
  rw [domainZeroOnly a ha,lessZeroRight] at lt
  exact False.elim (Equations.nz _ lt.symm)

def templatePredicate : L2Logic.Arithmetized.Relation 1 := .mem 0 (.proj 0)

theorem stepModel {B : Nat→M→Prop} (I : FullInduction B) : holds (B 0) step Fin.elim0 := by
  intro k h
  rw [holdsSub]
  have eq : (fun _ : Fin 1=>Arg.val (.succ (v 0):Arg 1) (Fin.cases k Fin.elim0))=Fin.cases (S k) Fin.elim0 := by
    funext i;exact Fin.cases rfl (fun z=>z.elim0) i
  rw [eq,tiExactM]
  intro prog
  rw [holdsInsert,tiExactM] at h
  have predEq : (fun a=>holds (B 0) jump (Fin.cases a (fun _=>Arg.val (.succ (v 0):Arg 1) (Fin.cases k Fin.elim0))))=(fun a=>JumpD (S k) (B 0) a) := by
    funext a;apply propext
    have ve : (fun _ : Fin 1=>Arg.val (.succ (v 0):Arg 1) (Fin.cases k Fin.elim0))=Fin.cases (S k) Fin.elim0 := eq
    rw [ve,jumpExactM]
  have hh (pg : ProgressiveD k (fun a=>JumpD (S k) (B 0) a)) : ∀ a, domainM k a=O→JumpD (S k) (B 0) a := by
    intro a ha
    have hpg := pg
    rw [← predEq] at hpg
    have res := h hpg a ha
    exact congrFun predEq a ▸ res
  have pe : property B templatePredicate Fin.elim0=B 0 := by
    funext a;unfold property templatePredicate modelHolds;rw [Equations.proj];rfl
  have j := jumpProgressiveD I k templatePredicate Fin.elim0
  rw [pe] at j
  have ex := extendAllD I k templatePredicate Fin.elim0
  rw [pe] at ex
  exact ex prog (hh (j prog))

#print axioms baseModel
#print axioms stepModel
end BeeperPA.Ordinal.Coding.Model.Canonical
