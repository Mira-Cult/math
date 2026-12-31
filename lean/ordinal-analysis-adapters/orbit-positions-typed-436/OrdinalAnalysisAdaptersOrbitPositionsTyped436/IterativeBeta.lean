import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTreeOps
import OrderTypeConfluence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence

/-- Exact annotated syntax substitution laws, including passage
through a type abstraction (where inserted terms shift their free types). -/
theorem termSubRen (t : Term) (r : Nat → Nat) (f : Nat → Term) :
    (t.ren r).sub f = t.sub (fun i => f (r i)) := by
  induction t generalizing r f with
  | var => rfl
  | lam a b ih => simp only [Term.ren,Term.sub,ih]; congr; funext i; cases i <;> rfl
  | app a b ia ib => simp [Term.ren,Term.sub,ia,ib]
  | gen k b ih => simp [Term.ren,Term.sub,ih]
  | spec b a ih => simp [Term.ren,Term.sub,ih]
  | ask b ih => simp [Term.ren,Term.sub,ih]

theorem termSubId (t : Term) : t.sub Term.var = t := by
  induction t with
  | var => rfl
  | lam a b ih => simp [Term.sub,show Term.upSub Term.var=Term.var by funext i; cases i <;> rfl,ih]
  | app a b ia ib => simp [Term.sub,ia,ib]
  | gen k b ih => simp [Term.sub,show (fun i => (Term.var i).tyRen (·+1)) = Term.var by rfl,ih]
  | spec a b ih => simp [Term.sub,ih]
  | ask a ih => simp [Term.sub,ih]

theorem termPlugLift (t a : Term) : (t.ren (·+1)).plug a = t := by
  unfold Term.plug
  rw [termSubRen,termSubId]

theorem termTySubRen (t : Term) (r : Nat → Nat) (f : Nat → Ty) :
    (t.tyRen r).tySub f = t.tySub (fun i => f (r i)) := by
  induction t generalizing r f with
  | var => rfl
  | lam a b ih => simp [Term.tyRen,Term.tySub,Ty.sub_ren,ih]
  | app a b ia ib => simp [Term.tyRen,Term.tySub,ia,ib]
  | gen k b ih => simp only [Term.tyRen,Term.tySub,ih]; congr; funext i; cases i <;> rfl
  | spec a b ih => simp [Term.tyRen,Term.tySub,Ty.sub_ren,ih]
  | ask a ih => simp [Term.tyRen,Term.tySub,ih]

theorem termTySubId (t : Term) : t.tySub Ty.var = t := by
  induction t with
  | var => rfl
  | lam a b ih => simp [Term.tySub,Ty.sub_id,ih]
  | app a b ia ib => simp [Term.tySub,ia,ib]
  | gen k b ih => simp [Term.tySub,show Ty.upSub Ty.var=Ty.var by funext i; cases i <;> rfl,ih]
  | spec a b ih => simp [Term.tySub,Ty.sub_id,ih]
  | ask a ih => simp [Term.tySub,ih]

theorem termTyPlugLift (t : Term) (a : Ty) : (t.tyRen (·+1)).tyPlug a = t := by
  unfold Term.tyPlug
  rw [termTySubRen,termTySubId]

theorem termTySubTermRen (t : Term) (f : Nat → Ty) (r : Nat → Nat) :
    (t.ren r).tySub f = (t.tySub f).ren r := by
  induction t generalizing f r <;> simp [Term.ren,Term.tySub, *]

abbrev Red := Multi Step

theorem Red.appL {a b : Term} (h : Red a b) (x : Term) : Red (.app a x) (.app b x) :=
  h.map (fun t => Term.app t x) (fun _ _ h => .appL h)
theorem Red.appR {a b : Term} (h : Red a b) (x : Term) : Red (.app x a) (.app x b) :=
  h.map (Term.app x) (fun _ _ h => .appR h)
theorem Red.lam {a b : Term} (h : Red a b) (A : Ty) : Red (.lam A a) (.lam A b) :=
  h.map (Term.lam A) (fun _ _ h => .lam h)
theorem Red.spec {a b : Term} (h : Red a b) (A : Ty) : Red (.spec a A) (.spec b A) :=
  h.map (fun t => Term.spec t A) (fun _ _ h => .spec h)

def apps : Term → List Term → Term
  | t,[] => t
  | t,x::xs => apps (.app t x) xs

theorem Red.apps {a b : Term} (h : Red a b) (xs : List Term) : Red (apps a xs) (apps b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.appL x)

theorem beta (A : Ty) (b x : Term) : Red (.app (.lam A b) x) (b.plug x) :=
  .next (.beta _ _ _) (.refl _)
theorem typeBeta (b : Term) (A : Ty) : Red (.spec (.gen .star b) A) (b.tyPlug A) :=
  .next (.typeBeta _ _ _) (.refl _)

#print axioms termPlugLift
#print axioms termTyPlugLift
end NativeLongAsk.IterativeCollapseTerms
