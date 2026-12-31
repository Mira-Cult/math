import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSelectedRecords
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeBranchReductions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (silentTrans silentTypeBeta)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty}

theorem lAbstractSilent (body : Tm g (.star::Δ) (LCtx Γ) (.var 0)) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) (v : ∀ t∈hs.terms,Value t) : Silent (lFold (lAbstract body) hR hs).term
      ((body.term.tyPlug R).sub (env hs.terms.reverse)) := by
  have e : (lFold (lAbstract body) hR hs).term = apps (.spec (lAbstract body).term R) hs.terms :=
    Values.applyTerm hs ((lAbstract body).spec R hR : Tm g Δ Γ (arrows (LHandlers R) R))
  rw [e]
  rw [lAbstractTerm]
  refine silentTrans (silentApps (silentTypeBeta .star _ R) _) ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopeSilent _ _ _ _ v
  rw [List.length_map,Values.lengthTerms]
  rfl

theorem jAbstractSilent (body : Tm g (.star::Δ) (JCtx Γ) (.var 0)) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (JHandlers R)) (v : ∀ t∈hs.terms,Value t) : Silent (jFold (jAbstract body) hR hs).term
      ((body.term.tyPlug R).sub (env hs.terms.reverse)) := by
  have e : (jFold (jAbstract body) hR hs).term = apps (.spec (jAbstract body).term R) hs.terms :=
    Values.applyTerm hs ((jAbstract body).spec R hR : Tm g Δ Γ (arrows (JHandlers R) R))
  rw [e]
  rw [jAbstractTerm]
  refine silentTrans (silentApps (silentTypeBeta .star _ R) _) ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopeSilent _ _ _ _ v
  rw [List.length_map,Values.lengthTerms]
  rfl

theorem jLeafSilent (tag : Tm g Δ Γ CN) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R))
    (vz : Value z.term) (vs : Value s.term) (vn : Value n.term) :
    Silent (jFold (jLeaf tag) hR (.cons z (.cons s (.cons n .nil)))).term (.app z.term tag.term) := by
  have vals : ∀ t∈(Values.cons z (.cons s (.cons n .nil))).terms,Value t := by
    intro t ht; simp only [Values.terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  refine silentTrans (jAbstractSilent _ hR _ vals) ?_
  change Silent (((Term.app (.var 2) ((tag.term.tyRen (·+1)).ren (·+3))).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t ⊢
  simp only [Term.tySub,Term.sub,t,env]
  exact .refl _

theorem jSuccSilent (tag : Tm g Δ Γ CN) (child : Tm g Δ Γ J) (hR : Graded g Δ R .star)
    (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R))
    (vz : Value z.term) (vs : Value s.term) (vn : Value n.term) :
    Silent (jFold (jSucc tag child) hR (.cons z (.cons s (.cons n .nil)))).term
      (.app (.app s.term tag.term) (apps (.spec child.term R) [z.term,s.term,n.term])) := by
  have vals : ∀ t∈(Values.cons z (.cons s (.cons n .nil))).terms,Value t := by
    intro t ht; simp only [Values.terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  refine silentTrans (jAbstractSilent _ hR _ vals) ?_
  change Silent (((Term.app (.app (.var 1) ((tag.term.tyRen (·+1)).ren (·+3)))
    (apps (.spec ((child.term.tyRen (·+1)).ren (·+3)) (.var 0)) [.var 2,.var 1,.var 0])).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  have c := restoreInsert child.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t c ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,t,c]
  exact .refl _

theorem jLimitSilent (tag : Tm g Δ Γ CN) (cover : Tm g Δ Γ (.arr CN CN)) (children : Tm g Δ Γ (.arr CN J))
    (hR : Graded g Δ R .star) (z : Tm g Δ Γ (.arr CN R)) (s : Tm g Δ Γ (arrows [CN,R] R))
    (n : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R))
    (vz : Value z.term) (vs : Value s.term) (vn : Value n.term) :
    Silent (jFold (jLimit tag cover children) hR (.cons z (.cons s (.cons n .nil)))).term
      (.app (.app (.app n.term tag.term) cover.term) (branchBody CN children.term R [z.term,s.term,n.term])) := by
  have vals : ∀ t∈(Values.cons z (.cons s (.cons n .nil))).terms,Value t := by
    intro t ht; simp only [Values.terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  refine silentTrans (jAbstractSilent _ hR _ vals) ?_
  change Silent (((Term.app (.app (.app (.var 0) ((tag.term.tyRen (·+1)).ren (·+3))) ((cover.term.tyRen (·+1)).ren (·+3)))
    (.lam CN (apps (.spec (.app (((children.term.tyRen (·+1)).ren (·+3)).ren (·+1)) (.var 0)) (.var 0)) [.var 3,.var 2,.var 1]))).tyPlug R).sub (env [n.term,s.term,z.term])) _
  have t := restoreInsert tag.term R [n.term,s.term,z.term] 3 rfl
  have k := restoreInsert cover.term R [n.term,s.term,z.term] 3 rfl
  have c := restoreUnder children.term R [n.term,s.term,z.term] 3 rfl
  unfold Term.tyPlug at t k c ⊢
  simp only [Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,env,Term.upSub,t,k,c,branchBody]
  exact .refl _

#print axioms lAbstractSilent
#print axioms jAbstractSilent
#print axioms jLeafSilent
#print axioms jSuccSilent
#print axioms jLimitSilent
end NativeLongAsk.IterativeCollapseTerms
