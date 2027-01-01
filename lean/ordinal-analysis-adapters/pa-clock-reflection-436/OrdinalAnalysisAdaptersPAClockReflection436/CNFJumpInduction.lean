import OrdinalAnalysisAdaptersPAClockReflection436.CNFAppendDomainModel
import GradedClockArithmetic.ArithInduction

/-! Gentzen's finite-cut transfinite-induction jump in a model of full
first-order arithmetic induction. The jump uses the *actual* raw CNF
prefix extension, not an abstract ordinal addition oracle. All auxiliary
predicates are concrete first-order numerical Relation syntax. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def domainR {m : Nat} (k : Nat) (p : PR m) : Relation m := .check (two domainCode (constant k) p)
def beforeR {m : Nat} (p q : PR m) : Relation m := .check (two rawLess p q)
def snocR {m : Nat} (p e : PR m) : PR m := two appendPR p (inc (pair e .zero))
def singletonR {m : Nat} (e : PR m) : PR m := inc (pair e .zero)
def atR {n m : Nat} (P : Relation (n+1)) (t : PR m) (xs : Fin n→PR m) : Relation m := substitute P (Fin.cases t xs)

private theorem atRExact (B : Nat→M→Prop) {n m : Nat} (P : Relation (n+1)) (t : PR m) (xs : Fin n→PR m) (v : Fin m→M) :
    modelHolds B (atR P t xs) v ↔ modelHolds B P (Fin.cases (Aperture.PRA.eval t v) (fun i=>Aperture.PRA.eval (xs i) v)) := by
  rw [atR,holdsSubstitute]
  have e : (fun i=>Aperture.PRA.eval (Fin.cases t xs i) v) = Fin.cases (Aperture.PRA.eval t v) (fun i=>Aperture.PRA.eval (xs i) v) := by
    funext i;exact Fin.cases rfl (fun _=>rfl) i
  rw [e]

@[local simp] theorem domainExact (B : Nat→M→Prop) {m : Nat} (k : Nat) (p : PR m) (v : Fin m→M) :
    modelHolds B (domainR k p) v ↔ domainM (lit k) (Aperture.PRA.eval p v)=O := by
  unfold domainR modelHolds
  rw [twoE,constE];rfl
@[local simp] theorem beforeExact (B : Nat→M→Prop) {m : Nat} (p q : PR m) (v : Fin m→M) :
    modelHolds B (beforeR p q) v ↔ lessM (Aperture.PRA.eval p v) (Aperture.PRA.eval q v)=O := by
  unfold beforeR modelHolds
  rw [twoE];rfl
@[local simp] theorem snocExact {m : Nat} (p e : PR m) (v : Fin m→M) : Aperture.PRA.eval (snocR p e) v=appendM (Aperture.PRA.eval p v) (consN (Aperture.PRA.eval e v) Z) := by rw [snocR,twoE,incE,pairE,Equations.zero];rfl
@[local simp] theorem singletonExact {m : Nat} (e : PR m) (v : Fin m→M) : Aperture.PRA.eval (singletonR e) v=consN (Aperture.PRA.eval e v) Z := by rw [singletonR,incE,pairE,Equations.zero];rfl

def property (B : Nat→M→Prop) {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (a : M) := modelHolds B P (Fin.cases a xs)
def Below (k : Nat) (P : M→Prop) (p : M) := ∀ a, domainM (lit k) a=O → lessM a p=O → P a
def Jump (k : Nat) (P : M→Prop) (e : M) := ∀ p, domainM (lit k) p=O → domainM (lit k) (appendM p (consN e Z))=O → Below k P p → Below k P (appendM p (consN e Z))

def belowR {n : Nat} (k : Nat) (P : Relation (n+1)) : Relation (n+1) :=
  .all (.imp (.and (domainR k (.proj 0)) (beforeR (.proj 0) (.proj 1)))
    (atR P (.proj 0) (fun j=>.proj j.succ.succ)))

theorem belowExact (B : Nat→M→Prop) {n : Nat} (k : Nat) (P : Relation (n+1)) (xs : Fin n→M) (p : M) :
    modelHolds B (belowR k P) (Fin.cases p xs) ↔ Below k (property B P xs) p := by
  simp only [belowR,modelHolds,modelAnd,domainExact,beforeExact,atRExact,Equations.proj,Fin.cases_zero]
  -- simplification of modelHolds before the exact relation lemmas can
  -- expose the literal check program, so explicitly normalize its PR call.
  unfold Below property
  constructor
  · intro h a ha hb
    exact h a ⟨ha,hb⟩
  · intro h a hab
    exact h a hab.1 hab.2

private theorem belowAt (B : Nat→M→Prop) {n m : Nat} (k : Nat) (P : Relation (n+1)) (t : PR m) (rs : Fin n→PR m) (v : Fin m→M) :
    modelHolds B (atR (belowR k P) t rs) v ↔ Below k (property B P (fun i=>Aperture.PRA.eval (rs i) v)) (Aperture.PRA.eval t v) := by rw [atRExact,belowExact]

def jumpR {n : Nat} (k : Nat) (P : Relation (n+1)) : Relation (n+1) :=
  let p := PR.proj (0:Fin (n+2))
  let ep := PR.proj (1:Fin (n+2))
  let q := snocR p ep
  let rs : Fin n→PR (n+2) := fun j=>.proj j.succ.succ
  .all (.imp (domainR k p) (.imp (domainR k q) (.imp (atR (belowR k P) p rs) (atR (belowR k P) q rs))))

theorem jumpExact (B : Nat→M→Prop) {n : Nat} (k : Nat) (P : Relation (n+1)) (xs : Fin n→M) (e : M) :
    modelHolds B (jumpR k P) (Fin.cases e xs) ↔ Jump k (property B P xs) e := by
  simp only [jumpR,modelHolds,domainExact,belowAt,snocExact,Equations.proj,Fin.cases_zero,Fin.cases_succ]
  rfl

/-- The allowed tail test has a flag: zero allows every tail; nonzero
restricts its lexical order below the one-exponent word [e]. -/
def tailAllowed (flag e t : M) := flag≠Z → lessM t (consN e Z)=O

def extensionR {n : Nat} (k : Nat) (P : Relation (n+1)) : Relation (n+3) :=
  -- Under the fresh p binder: [p,t,flag,e,params].
  let p := PR.proj (0:Fin (n+4))
  let t := PR.proj (1:Fin (n+4))
  let flag := PR.proj (2:Fin (n+4))
  let e := PR.proj (3:Fin (n+4))
  let q := two appendPR p t
  let rs : Fin n→PR (n+4) := fun i=>.proj i.succ.succ.succ.succ
  .all (.imp (.imp (.neg (eqF flag .zero)) (beforeR t (singletonR e)))
    (.imp (domainR k p) (.imp (domainR k q) (.imp (atR (belowR k P) p rs) (atR P q rs)))))

theorem extensionExact (B : Nat→M→Prop) {n : Nat} (k : Nat) (P : Relation (n+1)) (xs : Fin n→M) (t flag e : M) :
    modelHolds B (extensionR k P) (Fin.cases t (Fin.cases flag (Fin.cases e xs))) ↔
      ∀ p, tailAllowed flag e t → domainM (lit k) p=O → domainM (lit k) (appendM p t)=O → Below k (property B P xs) p → property B P xs (appendM p t) := by
  simp only [extensionR,modelHolds,eqModel,domainExact,beforeExact,atRExact,singletonExact,Equations.proj,Equations.zero,twoE,Fin.cases_zero,Fin.cases_succ,belowExact]
  rfl

#print axioms belowExact
#print axioms jumpExact
#print axioms extensionExact
end BeeperPA.Ordinal.Coding.Model
