import OrdinalAnalysisAdaptersPAClockReflection436.CNFFiniteTI

/-! The same finite-cut prefix-jump reasoning with the cutoff as an actual
model variable. This supplies the local schematic step (not uniform
transfinite induction across all cutoffs). -/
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

def domainD {m : Nat} (k p : PR m) : Relation m := .check (two domainCode k p)
def BelowD (k : M) (P : M→Prop) (p : M) := ∀ a, domainM k a=O → lessM a p=O → P a
def JumpD (k : M) (P : M→Prop) (e : M) := ∀ p, domainM k p=O → domainM k (appendM p (consN e Z))=O → BelowD k P p → BelowD k P (appendM p (consN e Z))
def ProgressiveD (k : M) (P : M→Prop) := ∀ a, domainM k a=O → BelowD k P a → P a

theorem domainDExact (B : Nat→M→Prop) {m : Nat} (k p : PR m) (v : Fin m→M) :
    modelHolds B (domainD k p) v ↔ domainM (Aperture.PRA.eval k v) (Aperture.PRA.eval p v)=O := by
  unfold domainD modelHolds
  rw [twoE];rfl

def belowD {n : Nat} (P : Relation (n+1)) : Relation (n+2) :=
  -- free [p,k,params]; bound [a,p,k,params]
  .all (.imp (.and (domainD (.proj 2) (.proj 0)) (beforeR (.proj 0) (.proj 1)))
    (atR P (.proj 0) (fun j=>.proj j.succ.succ.succ)))

def atD {n m : Nat} (P : Relation (n+2)) (t k : PR m) (xs : Fin n→PR m) : Relation m :=
  substitute P (Fin.cases t (Fin.cases k xs))

theorem atDExact (B : Nat→M→Prop) {n m : Nat} (P : Relation (n+2)) (t k : PR m) (xs : Fin n→PR m) (v : Fin m→M) :
    modelHolds B (atD P t k xs) v ↔ modelHolds B P (Fin.cases (Aperture.PRA.eval t v) (Fin.cases (Aperture.PRA.eval k v) (fun i=>Aperture.PRA.eval (xs i) v))) := by
  rw [atD,holdsSubstitute]
  have e : (fun i=>Aperture.PRA.eval (Fin.cases t (Fin.cases k xs) i) v)=Fin.cases (Aperture.PRA.eval t v) (Fin.cases (Aperture.PRA.eval k v) (fun i=>Aperture.PRA.eval (xs i) v)) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
  rw [e]

theorem atPExact (B : Nat→M→Prop) {n m : Nat} (P : Relation (n+1)) (t : PR m) (xs : Fin n→PR m) (v : Fin m→M) :
    modelHolds B (atR P t xs) v ↔ modelHolds B P (Fin.cases (Aperture.PRA.eval t v) (fun i=>Aperture.PRA.eval (xs i) v)) := by
  rw [atR,holdsSubstitute]
  have e : (fun i=>Aperture.PRA.eval (Fin.cases t xs i) v)=Fin.cases (Aperture.PRA.eval t v) (fun i=>Aperture.PRA.eval (xs i) v) := by
    funext i;exact Fin.cases rfl (fun _=>rfl) i
  rw [e]

theorem belowDExact (B : Nat→M→Prop) {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (p k : M) :
    modelHolds B (belowD P) (Fin.cases p (Fin.cases k xs)) ↔ BelowD k (property B P xs) p := by
  simp only [belowD,modelHolds,modelAnd,domainDExact,beforeExact,atPExact,Equations.proj,Fin.cases_zero,Fin.cases_succ]
  unfold BelowD property
  constructor
  · intro h a ha hb;exact h a ⟨ha,hb⟩
  · intro h a hab;exact h a hab.1 hab.2

theorem belowDAt (B : Nat→M→Prop) {n m : Nat} (P : Relation (n+1)) (t k : PR m) (rs : Fin n→PR m) (v : Fin m→M) :
    modelHolds B (atD (belowD P) t k rs) v ↔ BelowD (Aperture.PRA.eval k v) (property B P (fun i=>Aperture.PRA.eval (rs i) v)) (Aperture.PRA.eval t v) := by rw [atDExact,belowDExact]

def jumpD {n : Nat} (P : Relation (n+1)) : Relation (n+2) :=
  -- free [e,k,params]; bound [p,e,k,params]
  let p := PR.proj (0:Fin (n+3))
  let e := PR.proj (1:Fin (n+3))
  let k := PR.proj (2:Fin (n+3))
  let q := snocR p e
  let rs : Fin n→PR (n+3) := fun i=>.proj i.succ.succ.succ
  .all (.imp (domainD k p) (.imp (domainD k q) (.imp (atD (belowD P) p k rs) (atD (belowD P) q k rs))))

theorem jumpDExact (B : Nat→M→Prop) {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (e k : M) :
    modelHolds B (jumpD P) (Fin.cases e (Fin.cases k xs)) ↔ JumpD k (property B P xs) e := by
  simp only [jumpD,modelHolds,domainDExact,belowDAt,snocExact,Equations.proj,Fin.cases_zero,Fin.cases_succ]
  rfl

def extensionD {n : Nat} (P : Relation (n+1)) : Relation (n+4) :=
  -- bound [p,t,flag,e,k,params]
  let p := PR.proj (0:Fin (n+5))
  let t := PR.proj (1:Fin (n+5))
  let flag := PR.proj (2:Fin (n+5))
  let e := PR.proj (3:Fin (n+5))
  let k := PR.proj (4:Fin (n+5))
  let q := two appendPR p t
  let rs : Fin n→PR (n+5) := fun i=>.proj i.succ.succ.succ.succ.succ
  .all (.imp (.imp (.neg (eqF flag .zero)) (beforeR t (singletonR e)))
    (.imp (domainD k p) (.imp (domainD k q) (.imp (atD (belowD P) p k rs) (atR P q rs)))))

theorem extensionDExact (B : Nat→M→Prop) {n : Nat} (P : Relation (n+1)) (xs : Fin n→M) (t flag e k : M) :
    modelHolds B (extensionD P) (Fin.cases t (Fin.cases flag (Fin.cases e (Fin.cases k xs)))) ↔
      ∀ p, tailAllowed flag e t → domainM k p=O → domainM k (appendM p t)=O → BelowD k (property B P xs) p → property B P xs (appendM p t) := by
  simp only [extensionD,modelHolds,eqModel,domainDExact,beforeExact,atDExact,atPExact,singletonExact,Equations.proj,Equations.zero,twoE,Fin.cases_zero,Fin.cases_succ,belowDExact]
  rfl

#print axioms jumpDExact
#print axioms extensionDExact
end BeeperPA.Ordinal.Coding.Model
