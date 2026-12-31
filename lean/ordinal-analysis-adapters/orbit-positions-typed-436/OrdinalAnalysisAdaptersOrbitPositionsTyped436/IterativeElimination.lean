import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTelescopes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty}

def Values.terms {ts : List Ty} (x : Values g Δ Γ ts) : List Term :=
  match x with
  | .nil => []
  | .cons a as => a.term :: as.terms

theorem Values.lengthTerms {ts : List Ty} (x : Values g Δ Γ ts) : x.terms.length = ts.length := by
  induction x with
  | nil => rfl
  | cons x xs ih => simp [Values.terms,ih]

theorem Values.applyTerm {ts : List Ty} (xs : Values g Δ Γ ts) (f : Tm g Δ Γ (arrows ts R)) :
    (xs.apply f).term = apps f.term xs.terms := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih (f.app x)

theorem lamsTySub (as : List Ty) (b : Term) (f : Nat → Ty) :
    (lams as b).tySub f = lams (as.map (fun a => a.sub f)) (b.tySub f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [lams,Term.tySub,ih]

theorem lAbstractTerm (body : Tm g (.star::Δ) (LCtx Γ) (.var 0)) :
    (lAbstract body).term = .gen .star (lams (LHandlers (.var 0)) body.term) := rfl
theorem jAbstractTerm (body : Tm g (.star::Δ) (JCtx Γ) (.var 0)) :
    (jAbstract body).term = .gen .star (lams (JHandlers (.var 0)) body.term) := rfl

theorem lAbstractBeta (body : Tm g (.star::Δ) (LCtx Γ) (.var 0)) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) : Red (lFold (lAbstract body) hR hs).term
      ((body.term.tyPlug R).sub (env hs.terms.reverse)) := by
  have e : (lFold (lAbstract body) hR hs).term = apps (.spec (lAbstract body).term R) hs.terms :=
    Values.applyTerm hs ((lAbstract body).spec R hR : Tm g Δ Γ (arrows (LHandlers R) R))
  rw [e]
  rw [lAbstractTerm]
  refine (Red.apps (typeBeta _ R) _).trans ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopeBeta
  rw [List.length_map,Values.lengthTerms]
  rfl

theorem jAbstractBeta (body : Tm g (.star::Δ) (JCtx Γ) (.var 0)) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (JHandlers R)) : Red (jFold (jAbstract body) hR hs).term
      ((body.term.tyPlug R).sub (env hs.terms.reverse)) := by
  have e : (jFold (jAbstract body) hR hs).term = apps (.spec (jAbstract body).term R) hs.terms :=
    Values.applyTerm hs ((jAbstract body).spec R hR : Tm g Δ Γ (arrows (JHandlers R) R))
  rw [e]
  rw [jAbstractTerm]
  refine (Red.apps (typeBeta _ R) _).trans ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopeBeta
  rw [List.length_map,Values.lengthTerms]
  rfl

/- Specialization and the full telescope substitution eliminate any
Church index/tree constructor at an arbitrary result type. -/
#print axioms lAbstractBeta
#print axioms jAbstractBeta
end NativeLongAsk.IterativeCollapseTerms
