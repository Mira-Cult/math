import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeBeta
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms

theorem termRenSub (t : Term) (f : Nat → Term) (r : Nat → Nat) :
    (t.sub f).ren r = t.sub (fun i => (f i).ren r) := by
  induction t generalizing f r with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,Term.ren,ih]
    congr; funext i; cases i with
    | zero => rfl
    | succ i => simp [Term.upSub,termRen_comp,upRen]
  | app a b ia ib => simp [Term.ren,Term.sub,ia,ib]
  | gen k b ih => simp [Term.ren,Term.sub,ih,termRen_tyRen]
  | spec a b ih => simp [Term.ren,Term.sub,ih]
  | ask a ih => simp [Term.ren,Term.sub,ih]

theorem termSubLift (t : Term) (f : Nat → Term) :
    (t.ren (·+1)).sub (Term.upSub f) = (t.sub f).ren (·+1) := by
  rw [termSubRen,termRenSub]; rfl

theorem termTyRenSub (t : Term) (f : Nat → Term) (r : Nat → Nat) :
    (t.sub f).tyRen r = (t.tyRen r).sub (fun i => (f i).tyRen r) := by
  induction t generalizing f r with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,Term.tyRen,ih]
    congr; funext i; cases i with
    | zero => rfl
    | succ i => simp [Term.upSub,termRen_tyRen]
  | app a b ia ib => simp [Term.sub,Term.tyRen,ia,ib]
  | gen k b ih =>
    simp only [Term.sub,Term.tyRen,ih]
    congr; funext i; rw [termTyRen_comp,termTyRen_comp]; rfl
  | spec b a ih => simp [Term.sub,Term.tyRen,ih]
  | ask b ih => simp [Term.sub,Term.tyRen,ih]

theorem termSubComp (t : Term) (f h : Nat → Term) :
    (t.sub f).sub h = t.sub (fun i => (f i).sub h) := by
  induction t generalizing f h with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,ih]
    congr; funext i; cases i with
    | zero => rfl
    | succ i => exact termSubLift _ _
  | app a b ia ib => simp [Term.sub,ia,ib]
  | gen k b ih => simp [Term.sub,ih,termTyRenSub]
  | spec a b ih => simp [Term.sub,ih]
  | ask b ih => simp [Term.sub,ih]

#print axioms termSubComp
end NativeLongAsk.IterativeCollapseTerms
