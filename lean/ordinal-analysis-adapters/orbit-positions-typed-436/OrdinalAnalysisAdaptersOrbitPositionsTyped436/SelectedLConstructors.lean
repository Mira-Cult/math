import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedClassRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDecoratedTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (NumRep silentTrans silentSpec)

def rawLAbstract (t : Term) : Term := .gen .star (lams (LHandlers (.var 0)) t)
def lShift (t : Term) : Term := (t.tyRen (·+1)).ren (·+4)
def rawLZero : Term := rawLAbstract (.var 3)
def rawLSucc (t : Term) : Term := rawLAbstract (.app (.var 2) (apps (.spec (lShift t) (.var 0)) [.var 3,.var 2,.var 1,.var 0]))
def rawLBranch (T : Ty) (f : Term) : Term := .lam T
  (apps (.spec (.app ((lShift f).ren (·+1)) (.var 0)) (.var 0)) [.var 4,.var 3,.var 2,.var 1])
def rawLNum (f : Term) : Term := rawLAbstract (.app (.var 1) (rawLBranch CN f))
def rawLHigh (k f : Term) : Term := rawLAbstract (.app (.app (.var 0) (lShift k)) (rawLBranch W f))
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawLZeroTerm : (lZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term=rawLZero := rfl
theorem rawLSuccTerm (t : Tm g Δ Γ L) : (lSucc t).term=rawLSucc t.term := rfl
theorem rawLNumTerm (f : Tm g Δ Γ (.arr CN L)) : (lNum f).term=rawLNum f.term := rfl
theorem rawLHighTerm (k : Tm g Δ Γ CN) (f : Tm g Δ Γ (.arr W L)) : (lHigh k f).term=rawLHigh k.term f.term := rfl

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]
abbrev STree (b : I) := (selectedRepresentations wf sys b).tree
abbrev SLocal (b : I) := (selectedRepresentations wf sys b).localRep
abbrev SGlobal (b : I) := (selectedRepresentations wf sys b).global

theorem streeEq (b : I) (t : ClassTree wf b) (x : Term) :
    STree wf sys b t x ↔ SelectedTree wf sys b (fun c _=>SGlobal wf sys c) t x := by
  unfold STree SGlobal; rw [selectedRepresentationsEq wf sys b]; rfl

theorem streePrefix (b : I) (t : ClassTree wf b) {x y : Term} (h : Silent x y) (r : STree wf sys b t y) : STree wf sys b t x := by
  rw [streeEq wf sys] at r ⊢
  obtain ⟨v,e,hv,k⟩:=r
  exact ⟨v,silentTrans h e,hv,k⟩
theorem streeAfter (b : I) (t : ClassTree wf b) {x y : Term} (h : Silent x y) (r : STree wf sys b t x) : STree wf sys b t y := by
  rw [streeEq wf sys] at r ⊢
  obtain ⟨v,e,hv,k⟩:=r
  exact ⟨v,silentCancel h e hv,hv,k⟩
theorem streeFold (b : I) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x)
    {R : Ty} (h : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R) : h.rep (t.unroll wf) (h.run wf sys x) := by
  rw [streeEq wf sys] at r
  obtain ⟨v,e,hv,k⟩:=r
  exact h.closePrefix (silentApps (silentSpec e R) _) (k R h)

theorem sglobalEq (b : I) (t : ClassTree wf b) (w : Term) :
    SGlobal wf sys b t w ↔ ∃ v,Silent w v ∧ Value v ∧ ∀ o,sys.contains o b→SLocal wf sys b o t (rawWApply v (sys.package o).term) := by
  unfold SGlobal SLocal
  rw [selectedRepresentationsEq wf sys b]
  rfl

theorem sglobalAfter (b : I) (t : ClassTree wf b) {w v : Term} (h : Silent w v) (r : SGlobal wf sys b t w) : SGlobal wf sys b t v := by
  rw [sglobalEq wf sys] at r ⊢
  obtain ⟨x,e,hx,k⟩:=r
  exact ⟨x,silentCancel h e hx,hx,k⟩

theorem rawLAbstractRun {b : I} {R : Ty} (body : Term) (h : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R) :
    Silent (h.run wf sys (rawLAbstract body)) ((body.tyPlug R).sub (env (h.values wf sys).reverse)) := by
  change Silent (apps (.spec (.gen .star (lams (LHandlers (.var 0)) body)) R) (h.handlers wf sys)) _
  refine silentTrans (silentApps (NativeQuery.NativeSelectedSemantics.silentTypeBeta .star _ R) _) ?_
  unfold Term.tyPlug
  rw [lamsTySub]
  apply telescopePending
  · rfl
  · exact .cons h.zeroEval h.zeroValue (.cons h.succEval h.succValue (.cons h.numEval h.numValue (.cons h.highEval h.highValue .nil)))

/-- Evaluated handlers describe the same abstract answer laws. This
also applies when the original fields were pending projections. -/
def normalizedAnswer {b : I} {R : Ty} (h : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R) : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R := { h with
    zero := h.zeroV
    succ := h.succV
    num := h.numV
    high := h.highV
    zeroEval := .refl _
    succEval := .refl _
    numEval := .refl _
    highEval := .refl _ }

theorem streeFoldValues (b : I) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x) {R : Ty}
    (h : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R) : h.rep (t.unroll wf) (apps (.spec x R) (h.values wf sys)) :=
  streeFold wf sys b t x r (normalizedAnswer wf sys h)
theorem srepZero (b : I) : STree wf sys b (ClassTree.zero wf b) rawLZero := by
  rw [streeEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  rw [ClassTree.zero,ClassTree.unrollRoll]
  exact h.closePrefix (rawLAbstractRun wf sys (.var 3) h) h.zeroLaw

theorem srepSucc (b : I) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x) :
    STree wf sys b (ClassTree.succ wf t) (rawLSucc x) := by
  rw [streeEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  rw [ClassTree.succ,ClassTree.unrollRoll]
  apply h.closePrefix (rawLAbstractRun wf sys _ h)
  have c := restoreInsert x R [h.highV,h.numV,h.succV,h.zeroV] 4 rfl
  unfold Term.tyPlug at c ⊢
  simp only [LAnswer.values,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,lShift,env,c]
  exact h.succLaw (t.unroll wf) (apps (.spec x R) (h.values wf sys)) (streeFoldValues wf sys b t x r h)

/-- The raw numerical callback enters the actual L fold at the supplied
argument, evaluating only that argument before the administrative beta. -/
theorem rawLBranchApply (T : Ty) (f : Term) (R : Ty) (hs : List Term) {u : Term} (hu : Value u) :
    Silent (.app (branchBody T f R hs) u) (apps (.spec (.app f u) R) hs) := by
  have e:=NativeQuery.NativeSelectedSemantics.silentBeta T (apps (.spec (.app (f.ren (·+1)) (.var 0)) R) (hs.map (Term.ren (·+1)))) hu
  have eq : (apps (.spec (.app (f.ren (·+1)) (.var 0)) R) (hs.map (Term.ren (·+1)))).plug u=apps (.spec (.app f u) R) hs := by
    unfold Term.plug; rw [appsSub]; simp [Term.sub,termSubRen,termSubId,List.map_map,Function.comp_def]
  rw [eq] at e
  exact e

theorem srepNum (b : I) (t : Nat→ClassTree wf b) (f : Term)
    (r : ∀ n u,NumRep n u→STree wf sys b (t n) (.app f u)) : STree wf sys b (ClassTree.num wf t) (rawLNum f) := by
  rw [streeEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  rw [ClassTree.num,ClassTree.unrollRoll]
  apply h.closePrefix (rawLAbstractRun wf sys _ h)
  have c := restoreUnder f R [h.highV,h.numV,h.succV,h.zeroV] 4 rfl
  unfold Term.tyPlug at c ⊢
  simp only [LAnswer.values,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,lShift,rawLBranch,env,Term.upSub,c]
  apply h.numLaw (fun n=>(t n).unroll wf) (branchBody CN f R (h.values wf sys)) (.lam _ _)
  intro n u hu
  obtain ⟨v,e,hv⟩:=hu
  apply h.closePrefix (silentTrans (NativeQuery.NativeSelectedSemantics.silentAppR e (.lam _ _)) (rawLBranchApply CN f R _ hv.1))
  exact streeFoldValues wf sys b _ _ (r n v ⟨v,.refl _,hv⟩) h

theorem srepHigh {a b : I} (hba : lt b a) (t : ClassTree wf b→ClassTree wf a) (k f : Term)
    (hk : NumRep (sys.label b) k) (r : ∀ u w,SGlobal wf sys b u w→STree wf sys a (t u) (.app f w)) :
    STree wf sys a (ClassTree.high wf hba t) (rawLHigh k f) := by
  rw [streeEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  rw [ClassTree.high,ClassTree.unrollRoll]
  apply h.closePrefix (rawLAbstractRun wf sys _ h)
  have c := restoreUnder f R [h.highV,h.numV,h.succV,h.zeroV] 4 rfl
  have tag := restoreInsert k R [h.highV,h.numV,h.succV,h.zeroV] 4 rfl
  unfold Term.tyPlug at c tag ⊢
  simp only [LAnswer.values,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Term.tySub,appsTySub,List.map_cons,List.map_nil,Term.sub,appsSub,lShift,rawLBranch,env,Term.upSub,c,tag]
  apply h.highLaw ⟨b,hba⟩ (fun u=>(t u).unroll wf) k (branchBody W f R (h.values wf sys)) hk (.lam _ _)
  intro u w hw
  obtain ⟨v,e,hv,hr⟩:=(sglobalEq wf sys b u w).mp hw
  apply h.closePrefix (silentTrans (NativeQuery.NativeSelectedSemantics.silentAppR e (.lam _ _)) (rawLBranchApply W f R _ hv))
  exact streeFoldValues wf sys a _ _ (r u v ((sglobalEq wf sys b u v).mpr ⟨v,.refl _,hv,hr⟩)) h

#print axioms srepZero
#print axioms srepSucc
#print axioms srepNum
#print axioms srepHigh
end Abstract
end NativeLongAsk.IterativeCollapseTerms
