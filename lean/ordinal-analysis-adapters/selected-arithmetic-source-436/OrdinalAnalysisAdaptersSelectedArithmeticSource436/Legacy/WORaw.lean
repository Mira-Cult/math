import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedParity

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Scoped
open Aperture.Bridge
def legacyScopedWO (p : PR 2) (r : Nat) : F 0 r :=
  .allR (.imp (.and
    (.allN (.exN (legacyScopedGraph (.atN 1) (.atN 0))))
    (.allN (.allN (.allN (.imp
      (.and (legacyScopedGraph (.atN 2) (.atN 1)) (legacyScopedGraph (.atN 2) (.atN 0)))
      (.eq (.atN 1) (.atN 0)))))))
    (.exN (.exN (.exN (.and (legacyScopedGraph (.atN 2) (.atN 1))
      (.and (legacyScopedGraph (.succ (.atN 2)) (.atN 0))
        (.neg (legacyScopedRep p (Fin.cases (.atN 0) (Fin.cases (.atN 1) Fin.elim0)) (.succ .zero)))))))))

theorem legacyScopedWORaw (p : PR 2) (r : Nat) :
    (legacyScopedWO p r).raw=WO (Aperture.Formula.formula p) := by
  simp only [legacyScopedWO,F.raw,legacyScopedGraph,legacyScopedPair,N.raw,legacyScopedRepRaw,WO,graph,Aperture.Formula.formula]
  have e : (fun j : Fin 2 => (Fin.cases (N.atN 0) (Fin.cases (N.atN 1) Fin.elim0) j : N 3).raw) = Aperture.Formula.terms (.var 0) (Aperture.Formula.terms (.var 1) Fin.elim0) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>exact Fin.elim0 j
  rw [e]
  rfl

theorem legacyExSetRun {n r s : Nat} (m : Nat) (a : F (n+m) r) (f : Sets r s) :
    (legacyScopedEx m a).run N.atN f=legacyScopedEx m (a.run N.atN f) := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [legacyScopedEx,ih,F.run,upId]

theorem legacyConjSetRun {n r s : Nat} (m : Nat) (a : Fin m→F n r) (f : Sets r s) :
    (legacyScopedConj m a).run N.atN f=legacyScopedConj m (fun i=>(a i).run N.atN f) := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [legacyScopedConj,F.run,ih]

theorem legacyRepSetRun {k n r s : Nat} (p : PR k) (xs : Fin k→N n) (y : N n) (f : Sets r s) :
    (legacyScopedRep (r:=r) p xs y).run N.atN f=legacyScopedRep (r:=s) p xs y := by
  induction p generalizing n r s y with
  | zero | succ | proj=>simp only [legacyScopedRep,F.run,N.ident]
  | comp g gs ih jh=>simp only [legacyScopedRep,legacyExSetRun,F.run,legacyConjSetRun,ih,jh]
  | recN b t ih jh=>simp only [legacyScopedRep,F.run,N.ident,upId,ih,jh,legacyScopedGraph,liftZero]

theorem legacyWOSetRun (p : PR 2) {r s : Nat} (f : Sets r s) :
    (legacyScopedWO p r).run N.atN f=legacyScopedWO p s := by
  simp only [legacyScopedWO,F.run,N.ident,upId,legacyScopedGraph,liftZero,legacyRepSetRun]

#print axioms legacyScopedWORaw
#print axioms legacyWOSetRun
end ArithmeticCalculusL2.Scoped
