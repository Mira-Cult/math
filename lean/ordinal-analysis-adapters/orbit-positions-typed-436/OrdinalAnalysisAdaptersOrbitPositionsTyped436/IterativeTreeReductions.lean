import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeBeta
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty}

@[simp] theorem castTerm {a b : Ty} (x : Tm g Δ Γ a) (h : a=b) : (x.cast h).term=x.term := by cases h; rfl

theorem termSubVarRen (t : Term) (r : Nat → Nat) : t.sub (fun i => Term.var (r i)) = t.ren r := by
  rw [←termSubRen,termSubId]

theorem lZeroBeta (hR : Graded g Δ R .star) (z : Tm g Δ Γ R) (s : Tm g Δ Γ (.arr R R))
    (n : Tm g Δ Γ (.arr (.arr CN R) R)) (h : Tm g Δ Γ (arrows [CN,.arr W R] R)) :
    Red (lFold lZero hR (.cons z (.cons s (.cons n (.cons h .nil))))).term z.term := by
  simp only [lFold,Values.apply,Tm.app,Tm.spec,lZero,lAbstract,Tm.gen,Tm.lam,Tm.var]
  refine (Red.apps (typeBeta _ R) [z.term,s.term,n.term,h.term]).trans ?_
  simp only [apps,Term.tyPlug,Term.tySub,Ty.sub]
  refine (Red.apps (beta _ _ z.term) [s.term,n.term,h.term]).trans ?_
  simp only [apps,Term.plug,Term.sub,Term.upSub,Term.ren,upRen]
  refine (Red.apps (beta _ _ s.term) [n.term,h.term]).trans ?_
  simp only [apps,Term.plug,Term.sub,Term.upSub,Term.ren,upRen,termSubRen]
  refine (Red.apps (beta _ _ n.term) [h.term]).trans ?_
  simp only [apps,Term.plug,Term.sub,Term.upSub,Term.ren,upRen,termSubRen]
  refine (beta _ _ h.term).trans ?_
  simp only [Term.plug,termSubVarRen,termSubRen,termSubId]
  change Red ((z.term.sub (fun i => Term.var (i+1))).plug h.term) z.term
  rw [termSubVarRen,termPlugLift]
  exact .refl _

#print axioms lZeroBeta
end NativeLongAsk.IterativeCollapseTerms
