import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalClosedRules
/-! Pointwise elementary conditionals at every finite type. These are
lambda macros with scalar PR tests, not new higher-type eliminators.
They allow contraction to select a failing counterexample component
by evaluating the actual quantifier-free matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary
open Aperture.Bridge Aperture.Code

def defaultTerm (Γ : List Ty) : (A : Ty)→Term Γ A
  | .nat=>.zero
  | .arr a b=>.lam (defaultTerm (a::Γ) b)

def Pack.defaults (Γ : List Ty) : (xs : List Ty)→Pack Γ xs
  | []=>.nil
  | a::as=>.cons (defaultTerm Γ a) (defaults Γ as)

def selectCode : PR 3 := chooseZero (.proj 0) (.proj 1) (.proj 2)

def Term.choose {Γ : List Ty} : (A : Ty)→Term Γ .nat→Term Γ A→Term Γ A→Term Γ A
  | .nat,c,t,u=>.prim selectCode (Fin.cases c (Fin.cases t (fun _=>u)))
  | .arr _ b,c,t,u=>.lam (choose b (c.rename (fun {_} i=>.there i))
      (.app (t.rename (fun {_} i=>.there i)) (.var .here))
      (.app (u.rename (fun {_} i=>.there i)) (.var .here)))

def Pack.choose {Γ : List Ty} (c : Term Γ .nat) {xs : List Ty} :
    Pack Γ xs→Pack Γ xs→Pack Γ xs
  | .nil,.nil=>.nil
  | @Pack.cons _ A _ a as,.cons b bs=>.cons (Term.choose A c a b) (choose c as bs)

theorem Term.choose_den {Γ : List Ty} (A : Ty) (c : Term Γ .nat) (a b : Term Γ A)
    (f : Nat→Nat) (e : DEnv Γ) :
    (choose A c a b).den f e=if c.den f e=0 then a.den f e else b.den f e := by
  induction A generalizing Γ with
  | nat=>
    unfold choose
    simp only [Term.den,selectCode,runChoose]
    rfl
  | arr aTy bTy ih jh=>
    funext x
    change (choose bTy (c.rename (fun {_} i=>(Var.there i : Var (aTy::Γ) _)))
      (.app (a.rename (fun {_} i=>.there i)) (.var .here))
      (.app (b.rename (fun {_} i=>.there i)) (.var .here))).den f (extendD e x)=_
    rw [jh]
    have cr:=Term.rename_den (fun {_} i=>(Var.there i : Var (aTy::Γ) _)) c f e (extendD e x) (fun {_} _=>rfl)
    have ar:=Term.rename_den (fun {_} i=>(Var.there i : Var (aTy::Γ) _)) a f e (extendD e x) (fun {_} _=>rfl)
    have br:=Term.rename_den (fun {_} i=>(Var.there i : Var (aTy::Γ) _)) b f e (extendD e x) (fun {_} _=>rfl)
    simp only [Term.den,cr,ar,br,extendD]
    split <;> rfl

theorem Pack.choose_den {Γ : List Ty} (c : Term Γ .nat) {xs : List Ty}
    (a b : Pack Γ xs) (f : Nat→Nat) (e : DEnv Γ) :
    (choose c a b).den f e=if c.den f e=0 then a.den f e else b.den f e := by
  induction a with
  | nil=>cases b; split <;> rfl
  | cons a as ih=>
    cases b with
    | cons b bs=>
      simp only [choose,den,Term.choose_den,ih]
      split <;> simp_all

/-- Choose the second counterexample when the first one passes; choose
the first when it fails. A passing selected matrix entails both original
matrices. This is the actual elementary substitution for contraction. -/
def selectCounter {Γ : List Ty} (e : Functional.Env Γ) (p : L2Logic.L2.Form)
    (w : Pack Γ (Functional.shape p).witness)
    (a b : Pack Γ (Functional.shape p).counter) : Pack Γ (Functional.shape p).counter :=
  Pack.choose (Functional.matrix e p w a) b a

theorem selectCounterExact {Γ : List Ty} (e : Functional.Env Γ) (p : L2Logic.L2.Form)
    (w : Pack Γ (Functional.shape p).witness)
    (a b : Pack Γ (Functional.shape p).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    Functional.holds (e.den f ρ) p (w.den f ρ) ((selectCounter e p w a b).den f ρ) ↔
      Functional.holds (e.den f ρ) p (w.den f ρ) (a.den f ρ) ∧
      Functional.holds (e.den f ρ) p (w.den f ρ) (b.den f ρ) := by
  unfold selectCounter
  rw [Pack.choose_den]
  by_cases h : (Functional.matrix e p w a).den f ρ=0
  · simp [h,(Functional.matrixExact p e f ρ w a).mp h]
  · have bad:=fun q=>h ((Functional.matrixExact p e f ρ w a).mpr q)
    rw [ite_eq_right h]
    exact ⟨fun q=>False.elim (bad q),And.left⟩

#print axioms Term.choose
#print axioms Term.choose_den
#print axioms selectCounterExact
end Ground.Elementary
