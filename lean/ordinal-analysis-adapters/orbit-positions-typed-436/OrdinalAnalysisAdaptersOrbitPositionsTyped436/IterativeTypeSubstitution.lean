import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms

/-- Commuting all term/type substitutions on the literal annotated
syntax, including under independently nested term and type binders. -/
theorem termTyRenTySub (t : Term) (f : Nat→Ty) (r : Nat→Nat) :
    (t.tySub f).tyRen r = t.tySub (fun i=>(f i).ren r) := by
  induction t generalizing f r with
  | var => rfl
  | lam a b ih => simp [Term.tySub,Term.tyRen,Ty.ren_sub,ih]
  | app a b ia ib => simp [Term.tySub,Term.tyRen,ia,ib]
  | gen k b ih =>
    simp only [Term.tySub,Term.tyRen,ih]
    congr; funext i; cases i with
    | zero=>rfl
    | succ i=>simp [Ty.upSub,Ty.ren_comp,upRen]
  | spec a b ih => simp [Term.tySub,Term.tyRen,Ty.ren_sub,ih]
  | ask a ih => simp [Term.tySub,Term.tyRen,ih]

theorem termTySubLift (t : Term) (f : Nat→Ty) :
    (t.tyRen (·+1)).tySub (Ty.upSub f) = (t.tySub f).tyRen (·+1) := by
  rw [termTySubRen,termTyRenTySub]; rfl

theorem termTySubComp (t : Term) (f h : Nat→Ty) :
    (t.tySub f).tySub h = t.tySub (fun i=>(f i).sub h) := by
  induction t generalizing f h with
  | var => rfl
  | lam a b ih => simp [Term.tySub,Ty.sub_comp,ih]
  | app a b ia ib => simp [Term.tySub,ia,ib]
  | gen k b ih =>
    simp only [Term.tySub,ih]
    congr; funext i; cases i with
    | zero=>rfl
    | succ i=>exact Ty.sub_lift _ _
  | spec a b ih => simp [Term.tySub,Ty.sub_comp,ih]
  | ask a ih => simp [Term.tySub,ih]

theorem termTySubTermSub (t : Term) (f : Nat→Term) (s : Nat→Ty) :
    (t.sub f).tySub s = (t.tySub s).sub (fun i=>(f i).tySub s) := by
  induction t generalizing f s with
  | var=>rfl
  | lam a b ih=>
    simp only [Term.sub,Term.tySub,ih]
    congr; funext i; cases i with
    | zero=>rfl
    | succ i=>simp [Term.upSub,termTySubTermRen]
  | app a b ia ib=>simp [Term.sub,Term.tySub,ia,ib]
  | gen k b ih=>simp [Term.sub,Term.tySub,ih,termTySubLift]
  | spec a b ih=>simp [Term.sub,Term.tySub,ih]
  | ask a ih=>simp [Term.sub,Term.tySub,ih]

theorem termTyPlugTwice (t : Term) (p a : Ty) :
    (t.tySub (Ty.upSub (fun | 0=>p | i+1=>.var i))).tyPlug a =
      t.tySub (fun | 0=>a | 1=>p | i+2=>.var i) := by
  unfold Term.tyPlug
  rw [termTySubComp]
  congr; funext i
  cases i with
  | zero=>rfl
  | succ i=>cases i with
    | zero=>exact Ty.plug_lift p a
    | succ i=>rfl

#print axioms termTySubTermSub
#print axioms termTyPlugTwice
end NativeLongAsk.IterativeCollapseTerms
