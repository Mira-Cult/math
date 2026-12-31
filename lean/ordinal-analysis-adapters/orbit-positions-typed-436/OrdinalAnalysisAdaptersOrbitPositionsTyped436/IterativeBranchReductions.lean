import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeConstructorReductions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty}

def branchBody (T : Ty) (f : Term) (R : Ty) (hs : List Term) : Term :=
  .lam T (apps (.spec (.app (f.ren (·+1)) (.var 0)) R) (hs.map (Term.ren (·+1))))

/-- Actual delayed Church numerical constructor at arbitrary answer type. -/
theorem lNumBeta (children : Tm g Δ Γ (.arr CN L)) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ R) (s : Tm g Δ Γ (.arr R R)) (n : Tm g Δ Γ (.arr (.arr CN R) R))
    (h : Tm g Δ Γ (arrows [CN,.arr W R] R)) :
    Red (lFold (lNum children) hR (.cons z (.cons s (.cons n (.cons h .nil))))).term
      (.app n.term (branchBody CN children.term R [z.term,s.term,n.term,h.term])) := by
  refine (lAbstractBeta _ hR _).trans ?_
  change Red (((Term.app (.var 1) (.lam CN (apps (.spec (.app (((children.term.tyRen (·+1)).ren (·+4)).ren (·+1)) (.var 0)) (.var 0))
    [.var 4,.var 3,.var 2,.var 1]))).tyPlug R).sub (env [h.term,n.term,s.term,z.term])) _
  have c := restoreUnder children.term R [h.term,n.term,s.term,z.term] 4 rfl
  unfold Term.tyPlug at c ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,Term.upSub,c,branchBody]
  exact .refl _

/-- Actual delayed higher constructor: the local callback receives the
shared W package representation at each branch. -/
theorem lHighBeta (tag : Tm g Δ Γ CN) (children : Tm g Δ Γ (.arr W L)) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ R) (s : Tm g Δ Γ (.arr R R)) (n : Tm g Δ Γ (.arr (.arr CN R) R))
    (h : Tm g Δ Γ (arrows [CN,.arr W R] R)) :
    Red (lFold (lHigh tag children) hR (.cons z (.cons s (.cons n (.cons h .nil))))).term
      (.app (.app h.term tag.term) (branchBody W children.term R [z.term,s.term,n.term,h.term])) := by
  refine (lAbstractBeta _ hR _).trans ?_
  change Red (((Term.app (.app (.var 0) ((tag.term.tyRen (·+1)).ren (·+4))) (.lam W
    (apps (.spec (.app (((children.term.tyRen (·+1)).ren (·+4)).ren (·+1)) (.var 0)) (.var 0))
    [.var 4,.var 3,.var 2,.var 1]))).tyPlug R).sub (env [h.term,n.term,s.term,z.term])) _
  have c := restoreUnder children.term R [h.term,n.term,s.term,z.term] 4 rfl
  have t := restoreInsert tag.term R [h.term,n.term,s.term,z.term] 4 rfl
  unfold Term.tyPlug at c t ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,Term.upSub,c,t,branchBody]
  exact .refl _

/-- Actual decorated leaf. -/
theorem jLeafBeta (tag : Tm g Δ Γ CN) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R)) :
    Red (jFold (jLeaf tag) hR (.cons z (.cons s (.cons n .nil)))).term (.app z.term tag.term) := by
  refine (jAbstractBeta _ hR _).trans ?_
  change Red (((Term.app (.var 2) ((tag.term.tyRen (·+1)).ren (·+3))).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t ⊢
  simp only [Term.tySub,Term.sub,t,env]
  exact .refl _

theorem jSuccBeta (tag : Tm g Δ Γ CN) (child : Tm g Δ Γ J) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R)) :
    Red (jFold (jSucc tag child) hR (.cons z (.cons s (.cons n .nil)))).term
      (.app (.app s.term tag.term) (apps (.spec child.term R) [z.term,s.term,n.term])) := by
  refine (jAbstractBeta _ hR _).trans ?_
  change Red (((Term.app (.app (.var 1) ((tag.term.tyRen (·+1)).ren (·+3)))
    (apps (.spec ((child.term.tyRen (·+1)).ren (·+3)) (.var 0)) [.var 2,.var 1,.var 0])).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  have c := restoreInsert child.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t c ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,t,c]
  exact .refl _

theorem jLimitBeta (tag : Tm g Δ Γ CN) (cover : Tm g Δ Γ (.arr CN CN)) (children : Tm g Δ Γ (.arr CN J))
    (hR : Graded g Δ R .star) (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R)) :
    Red (jFold (jLimit tag cover children) hR (.cons z (.cons s (.cons n .nil)))).term
      (.app (.app (.app n.term tag.term) cover.term) (branchBody CN children.term R [z.term,s.term,n.term])) := by
  refine (jAbstractBeta _ hR _).trans ?_
  change Red (((Term.app (.app (.app (.var 0) ((tag.term.tyRen (·+1)).ren (·+3))) ((cover.term.tyRen (·+1)).ren (·+3)))
    (.lam CN (apps (.spec (.app (((children.term.tyRen (·+1)).ren (·+3)).ren (·+1)) (.var 0)) (.var 0)) [.var 3,.var 2,.var 1]))).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  have k := restoreInsert cover.term R [n.term,s.term,z.term] 3 rfl
  have c := restoreUnder children.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t k c ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,Term.upSub,t,k,c,branchBody]
  exact .refl _

#print axioms lNumBeta
#print axioms lHighBeta
#print axioms jLeafBeta
#print axioms jSuccBeta
#print axioms jLimitBeta
end NativeLongAsk.IterativeCollapseTerms
