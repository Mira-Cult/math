import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeRecordReductions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R A : Ty}

theorem lFoldTerm (x : Tm g Δ Γ L) (hR : Graded g Δ R .star) (hs : Values g Δ Γ (LHandlers R)) :
    (lFold x hR hs).term = apps (.spec x.term R) hs.terms :=
  Values.applyTerm hs (x.spec R hR : Tm g Δ Γ (arrows (LHandlers R) R))
theorem jFoldTerm (x : Tm g Δ Γ J) (hR : Graded g Δ R .star) (hs : Values g Δ Γ (JHandlers R)) :
    (jFold x hR hs).term = apps (.spec x.term R) hs.terms :=
  Values.applyTerm hs (x.spec R hR : Tm g Δ Γ (arrows (JHandlers R) R))

theorem lInsertTerm (x : Tm g Δ Γ A) : (lInsert x).term = (x.term.tyRen (·+1)).ren (·+4) := rfl
theorem jInsertTerm (x : Tm g Δ Γ A) : (jInsert x).term = (x.term.tyRen (·+1)).ren (·+3) := rfl

theorem specializeInsert (x : Term) (r : Ty) (n : Nat) :
    ((x.tyRen (·+1)).ren (·+n)).tyPlug r = x.ren (·+n) := by
  unfold Term.tyPlug
  rw [termTySubTermRen,termTySubRen,termTySubId]

theorem restoreInsert (x : Term) (r : Ty) (xs : List Term) (n : Nat) (h : xs.length=n) :
    (((x.tyRen (·+1)).ren (·+n)).tyPlug r).sub (env xs) = x := by
  rw [specializeInsert,←h,aboveShift]

theorem restoreUnder (x : Term) (r : Ty) (xs : List Term) (n : Nat) (h : xs.length=n) :
    ((((x.tyRen (·+1)).ren (·+n)).ren (·+1)).tyPlug r).sub (Term.upSub (env xs)) = x.ren (·+1) := by
  rw [termRen_comp]
  have eq : (fun i => i+n+1) = (·+(n+1)) := by funext i; omega
  rw [eq,specializeInsert,termSubRen]
  have he : (fun i => Term.upSub (env xs) (i+(n+1))) = (fun i => Term.var (i+1)) := by
    funext i
    have e : i+(n+1)=(i+n)+1 := by omega
    rw [e]; change (env xs (i+n)).ren (·+1) = _
    rw [envAbove _ _ (by omega)]
    simp [h,Term.ren]
  rw [he]
  exact (termSubRen x (·+1) Term.var).symm.trans (congrArg (fun t => t) (termSubId (x.ren (·+1))))

-- A direct use of the generic actual telescope reduction.
theorem lSuccBeta (x : Tm g Δ Γ L) (hR : Graded g Δ R .star) (z : Tm g Δ Γ R)
    (s : Tm g Δ Γ (.arr R R)) (n : Tm g Δ Γ (.arr (.arr CN R) R))
    (h : Tm g Δ Γ (arrows [CN,.arr W R] R)) :
    let hs : Values g Δ Γ (LHandlers R) := .cons z (.cons s (.cons n (.cons h .nil)))
    Red (lFold (lSucc x) hR hs).term (.app s.term (lFold x hR hs).term) := by
  dsimp only
  have e : (lFold (lInsert x) (varZeroG g Δ) lHandlersIn).term = apps (.spec (lInsert x).term (.var 0)) [.var 3,.var 2,.var 1,.var 0] :=
    lFoldTerm (lInsert x) (varZeroG g Δ) lHandlersIn
  refine (lAbstractBeta _ hR _).trans ?_
  simp only [Tm.app,Tm.var,e,lInsertTerm,Values.terms,Term.tyPlug,Term.tySub,appsTySub,appsSub,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.map_cons,List.map_nil,Term.sub,env,
    termTySubTermRen,termTySubRen,termTySubId]
  rw [show ((fun x : Nat => Ty.var x)) = Ty.var from rfl]
  change Red (.app s.term (apps (.spec ((x.term.ren (·+4)).sub (env [h.term,n.term,s.term,z.term])) R)
    [z.term,s.term,n.term,h.term])) (.app s.term (lFold x hR _).term)
  rw [show ((x.term.ren (·+4)).sub (env [h.term,n.term,s.term,z.term])) = x.term from aboveShift _ _]
  have e2 : (lFold x hR (.cons z (.cons s (.cons n (.cons h .nil))))).term = apps (.spec x.term R) [z.term,s.term,n.term,h.term] :=
    lFoldTerm x hR (.cons z (.cons s (.cons n (.cons h .nil))))
  exact (congrArg (fun t => Red (.app s.term (apps (.spec x.term R) [z.term,s.term,n.term,h.term])) (.app s.term t)) e2).mpr (.refl _)

#print axioms lSuccBeta
end NativeLongAsk.IterativeCollapseTerms
