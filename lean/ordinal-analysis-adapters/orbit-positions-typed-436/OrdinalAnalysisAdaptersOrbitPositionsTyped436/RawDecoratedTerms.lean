import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (NumRep silentTrans silentTypeBeta silentAppR)

def rawJAbstract (t : Term) : Term := .gen .star (lams (JHandlers (.var 0)) t)
def jShift (t : Term) : Term := (t.tyRen (·+1)).ren (·+3)
def rawJLeaf (tag : Term) : Term := rawJAbstract (.app (.var 2) (jShift tag))
def rawJSucc (tag child : Term) : Term := rawJAbstract (.app (.app (.var 1) (jShift tag))
  (apps (.spec (jShift child) (.var 0)) [.var 2,.var 1,.var 0]))
def rawJLimit (tag cover children : Term) : Term := rawJAbstract
  (.app (.app (.app (.var 0) (jShift tag)) (jShift cover))
    (.lam CN (apps (.spec (.app ((jShift children).ren (·+1)) (.var 0)) (.var 0)) [.var 3,.var 2,.var 1])))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawJLeafTerm (tag : Tm g Δ Γ CN) : (jLeaf tag).term = rawJLeaf tag.term := rfl
theorem rawJSuccTerm (tag : Tm g Δ Γ CN) (child : Tm g Δ Γ J) : (jSucc tag child).term = rawJSucc tag.term child.term := rfl
theorem rawJLimitTerm (tag : Tm g Δ Γ CN) (cover : Tm g Δ Γ (.arr CN CN)) (children : Tm g Δ Γ (.arr CN J)) :
    (jLimit tag cover children).term = rawJLimit tag.term cover.term children.term := rfl

theorem rawJAbstractRun {R : Ty} (body : Term) (h : JAnswer g R) :
    Silent (h.run (rawJAbstract body)) ((body.tyPlug R).sub (env h.handlers.reverse)) := by
  change Silent (apps (.spec (.gen .star (lams (JHandlers (.var 0)) body)) R) h.handlers) _
  refine silentTrans (silentApps (silentTypeBeta .star _ R) _) ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopeSilent
  · rfl
  · intro t ht; simp only [JAnswer.handlers,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact h.leafValue
    · exact h.succValue
    · exact h.limitValue

theorem JRep.rawLeaf {a : Nat} (tag : Term) (ht : NumRep a tag) : JRep g (.leaf a) (rawJLeaf tag) := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  apply h.closePrefix (rawJAbstractRun _ h)
  have t := restoreInsert tag R [h.limit,h.succ,h.leaf] 3 rfl
  unfold Term.tyPlug at t ⊢
  simpa only [JAnswer.handlers,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,Term.sub,jShift,t,env] using h.leafLaw a tag ht

theorem JRep.rawSucc {a : Nat} {d : Decorated} (tag child : Term) (ht : NumRep a tag) (hc : JRep g d child) :
    JRep g (.succ a d) (rawJSucc tag child) := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  apply h.closePrefix (rawJAbstractRun _ h)
  have t := restoreInsert tag R [h.limit,h.succ,h.leaf] 3 rfl
  have c := restoreInsert child R [h.limit,h.succ,h.leaf] 3 rfl
  unfold Term.tyPlug at t c ⊢
  simp only [JAnswer.handlers,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,jShift,env,t,c]
  exact h.succLaw a d tag (h.run child) ht (hc.fold h)

theorem JRep.rawLimit {a : Nat} {cover : Nat→Nat} {children : Nat→Decorated} (tag c cs : Term)
    (ht : NumRep a tag) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hs : ∀ n u,NumRep n u→JRep g (children n) (.app cs u)) : JRep g (.limit a cover children) (rawJLimit tag c cs) := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  apply h.closePrefix (rawJAbstractRun _ h)
  have t := restoreInsert tag R [h.limit,h.succ,h.leaf] 3 rfl
  have k := restoreInsert c R [h.limit,h.succ,h.leaf] 3 rfl
  have f := restoreUnder cs R [h.limit,h.succ,h.leaf] 3 rfl
  unfold Term.tyPlug at t k f ⊢
  have r := h.limitLaw a cover children tag c (branchBody CN cs R h.handlers) ht hc (by
    intro n u hu
    obtain ⟨v,e,hv⟩:=hu
    exact h.closePrefix (silentTrans (silentAppR e (f:=branchBody CN cs R h.handlers) (.lam _ _)) (branchApplySelected cs R h.handlers hv.1))
      ((hs n v ⟨v,.refl _,hv⟩).fold h))
  simp only [JAnswer.handlers,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,jShift,env,Term.upSub,t,k,f,branchBody]
  exact r

/-- Inserting a lexical payload below n binders commutes with term
substitution in the exact annotated calculus. -/
theorem shiftedSub (t : Term) (n : Nat) (f : Nat→Term) :
    (t.ren (·+n)).sub (liftEnv n f) = (t.sub f).ren (·+n) := by
  induction n with
  | zero => change (t.ren id).sub f = (t.sub f).ren id; rw [termRen_id,termRen_id]
  | succ n ih =>
    have e (t : Term) : t.ren (·+(n+1)) = (t.ren (·+n)).ren (·+1) := by rw [termRen_comp]; rfl
    rw [e t,liftEnv,termSubLift,ih,←e]

theorem jShiftSub (t : Term) (f : Nat→Term) :
    (jShift t).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1))) = jShift (t.sub f) := by
  unfold jShift
  rw [shiftedSub,termTyRenSub]

theorem rawJLeafSub (tag : Term) (f : Nat→Term) : (rawJLeaf tag).sub f = rawJLeaf (tag.sub f) := by
  simp only [rawJLeaf,rawJAbstract,Term.sub,lamsSub]
  change Term.gen .star (lams (JHandlers (.var 0)) (Term.app (.var 2) ((jShift tag).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1)))))) = _
  rw [jShiftSub]

theorem rawJSuccSub (tag child : Term) (f : Nat→Term) : (rawJSucc tag child).sub f = rawJSucc (tag.sub f) (child.sub f) := by
  simp only [rawJSucc,rawJAbstract,Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil]
  change Term.gen .star (lams (JHandlers (.var 0)) (.app (.app (.var 1) ((jShift tag).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1)))))
    (apps (.spec ((jShift child).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1)))) (.var 0)) [.var 2,.var 1,.var 0]))) = _
  rw [jShiftSub,jShiftSub]

theorem rawJLimitSub (tag cover children : Term) (f : Nat→Term) :
    (rawJLimit tag cover children).sub f = rawJLimit (tag.sub f) (cover.sub f) (children.sub f) := by
  simp only [rawJLimit,rawJAbstract,Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil]
  change Term.gen .star (lams (JHandlers (.var 0)) (.app (.app (.app (.var 0)
    ((jShift tag).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1))))) ((jShift cover).sub (liftEnv 3 (fun i=>(f i).tyRen (·+1)))))
    (.lam CN (apps (.spec (.app (((jShift children).ren (·+1)).sub (Term.upSub (liftEnv 3 (fun i=>(f i).tyRen (·+1))))) (.var 0)) (.var 0)) [.var 3,.var 2,.var 1])))) = _
  rw [termSubLift,jShiftSub,jShiftSub,jShiftSub]

/-- Typed source constructors remain thin wrappers of the same raw
selected representation, with no typing restriction on observers. -/
theorem JRep.leaf {a : Nat} (tag : Tm g [] [] CN) (ht : NumRep a tag.term) : JRep g (.leaf a) (jLeaf tag).term :=
  JRep.rawLeaf tag.term ht

theorem JRep.succ {a : Nat} {d : Decorated} (tag : Tm g [] [] CN) (child : Tm g [] [] J)
    (ht : NumRep a tag.term) (hc : JRep g d child.term) : JRep g (.succ a d) (jSucc tag child).term :=
  JRep.rawSucc tag.term child.term ht hc

theorem JRep.limit {a : Nat} {cover : Nat→Nat} {children : Nat→Decorated}
    (tag : Tm g [] [] CN) (c : Tm g [] [] (.arr CN CN)) (cs : Tm g [] [] (.arr CN J))
    (ht : NumRep a tag.term) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c.term u))
    (hs : ∀ n u,NumRep n u→JRep g (children n) (.app cs.term u)) : JRep g (.limit a cover children) (jLimit tag c cs).term :=
  JRep.rawLimit tag.term c.term cs.term ht hc hs

#print axioms JRep.rawLeaf
#print axioms JRep.rawSucc
#print axioms JRep.rawLimit
#print axioms rawJLimitSub
end NativeLongAsk.IterativeCollapseTerms
