import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSubstitution
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open OrderGradedTyping

/-- Term-variable closure of the actual annotated syntax (independent
of type-variable scoping). -/
def ClosedAt (d : Nat) : Term→Prop
  | .var i => i<d
  | .lam _ t => ClosedAt (d+1) t
  | .app t u => ClosedAt d t∧ClosedAt d u
  | .gen _ t | .spec t _ | .ask t => ClosedAt d t

theorem typedClosed {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) : ClosedAt Γ.length t := by
  induction h with
  | var e _ => exact List.getElem?_eq_some_iff.mp e |>.choose
  | lam h t ih => exact ih
  | app f x ihf ihx => exact ⟨ihf,ihx⟩
  | gen h t ih => simpa [ClosedAt] using ih
  | spec t h ih => exact ih
  | ask t ih => exact ih
  | conv t h ih => exact ih

theorem closedRen {d : Nat} {t : Term} (h : ClosedAt d t) (r : Nat→Nat) (hr : ∀ i,i<d→r i=i) : t.ren r=t := by
  induction t generalizing d r with
  | var i => exact congrArg Term.var (hr i h)
  | lam a b ih =>
    apply congrArg (Term.lam a)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upRen,hr i (by omega)]
  | app a b ia ib => simp only [Term.ren,ia h.1 r hr,ib h.2 r hr]
  | gen k b ih => exact congrArg (Term.gen k) (ih h r hr)
  | spec b a ih => exact congrArg (fun t=>Term.spec t a) (ih h r hr)
  | ask b ih => exact congrArg Term.ask (ih h r hr)

theorem closedSub {d : Nat} {t : Term} (h : ClosedAt d t) (f : Nat→Term) (hf : ∀ i,i<d→f i=.var i) : t.sub f=t := by
  induction t generalizing d f with
  | var i => exact hf i h
  | lam a b ih =>
    apply congrArg (Term.lam a)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [Term.upSub,hf i (by omega),Term.ren]
  | app a b ia ib => simp only [Term.sub,ia h.1 f hf,ib h.2 f hf]
  | gen k b ih =>
    apply congrArg (Term.gen k)
    apply ih h
    intro i hi; rw [hf i hi]; rfl
  | spec b a ih => exact congrArg (fun t=>Term.spec t a) (ih h f hf)
  | ask b ih => exact congrArg Term.ask (ih h f hf)

theorem closedTmRen {g : Nat} {Δ : List Kind} {a : Ty} (t : Tm g Δ [] a) (r : Nat→Nat) : t.term.ren r=t.term :=
  closedRen (typedClosed t.typed) r (fun _ h=>False.elim (Nat.not_lt_zero _ h))
theorem closedTmSub {g : Nat} {Δ : List Kind} {a : Ty} (t : Tm g Δ [] a) (f : Nat→Term) : t.term.sub f=t.term :=
  closedSub (typedClosed t.typed) f (fun _ h=>False.elim (Nat.not_lt_zero _ h))

#print axioms closedTmSub
end NativeLongAsk.IterativeCollapseTerms
