import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLConstructors
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TreeAdditionRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

-- Raw constructor substitution commutation for the actual syntax.
theorem lShiftSub (t : Term) (f : Nat→Term) :
    (lShift t).sub (liftEnv 4 (fun i=>(f i).tyRen (·+1))) = lShift (t.sub f) := by
  unfold lShift; rw [shiftedSub,termTyRenSub]
theorem rawLSuccSub (t : Term) (f : Nat→Term) : (rawLSucc t).sub f = rawLSucc (t.sub f) := by
  simp only [rawLSucc,rawLAbstract,Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil]
  change Term.gen .star (lams (LHandlers (.var 0)) (.app (.var 2)
    (apps (.spec ((lShift t).sub (liftEnv 4 (fun i=>(f i).tyRen (·+1)))) (.var 0)) [.var 3,.var 2,.var 1,.var 0]))) = _
  rw [lShiftSub]
theorem rawLNumSub (t : Term) (f : Nat→Term) : (rawLNum t).sub f = rawLNum (t.sub f) := by
  simp only [rawLNum,rawLAbstract,rawLBranch,Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil]
  change Term.gen .star (lams (LHandlers (.var 0)) (.app (.var 1)
    (.lam CN (apps (.spec (.app (((lShift t).ren (·+1)).sub (Term.upSub (liftEnv 4 (fun i=>(f i).tyRen (·+1))))) (.var 0)) (.var 0)) [.var 4,.var 3,.var 2,.var 1])))) = _
  rw [termSubLift,lShiftSub]
theorem rawLHighSub (k t : Term) (f : Nat→Term) : (rawLHigh k t).sub f = rawLHigh (k.sub f) (t.sub f) := by
  simp only [rawLHigh,rawLAbstract,rawLBranch,Term.sub,lamsSub,appsSub,List.map_cons,List.map_nil]
  change Term.gen .star (lams (LHandlers (.var 0)) (.app (.app (.var 0)
    ((lShift k).sub (liftEnv 4 (fun i=>(f i).tyRen (·+1))))) (.lam W
    (apps (.spec (.app (((lShift t).ren (·+1)).sub (Term.upSub (liftEnv 4 (fun i=>(f i).tyRen (·+1))))) (.var 0)) (.var 0)) [.var 4,.var 3,.var 2,.var 1])))) = _
  rw [termSubLift,lShiftSub,lShiftSub]

def rawSuccFn : Term := .lam L (rawLSucc (.var 0))
def rawNumFn : Term := .lam (.arr CN L) (rawLNum (.var 0))
def rawHighFn : Term := .lam CN (.lam (.arr W L) (rawLHigh (.var 1) (.var 0)))
def rawLAdd (x y : Term) : Term := apps (.spec y L) [x,rawSuccFn,rawNumFn,rawHighFn]

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawLAddTerm (x y : Tm g Δ Γ L) : (lAdd x y).term=rawLAdd x.term y.term := rfl

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]
variable {a : I}

theorem selectedAddSuccLaw (u : ClassTree wf a) (t : RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val)) (x : Term)
    (r : STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) t)) x) :
    STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) (.succ t))) (.app rawSuccFn x) := by
  obtain ⟨v,e,hv,hrep⟩ := (streeEq wf sys a _ _).mp r
  apply streePrefix wf sys a _ (silentAppR e (f:=rawSuccFn) (.lam _ _))
  have b := silentBeta L (rawLSucc (.var 0)) hv
  have eq : (rawLSucc (.var 0)).plug v=rawLSucc v := by unfold Term.plug; rw [rawLSuccSub]; rfl
  rw [eq] at b
  apply streePrefix wf sys a _ b
  change STree wf sys a (ClassTree.roll wf (.succ (RawTree.add (u.unroll wf) t))) (rawLSucc v)
  have h := srepSucc wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) t)) v ((streeEq wf sys a _ _).mpr ⟨v,.refl _,hv,hrep⟩)
  simpa only [ClassTree.succ,ClassTree.unrollRoll] using h

theorem selectedAddNumLaw (u : ClassTree wf a) (f : Nat→RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val)) (x : Term) (hx : Value x)
    (r : ∀ n k,NumRep n k→STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) (f n))) (.app x k)) :
    STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) (.num f))) (.app rawNumFn x) := by
  have e:=silentBeta (.arr CN L) (rawLNum (.var 0)) hx
  have eq : (rawLNum (.var 0)).plug x=rawLNum x := by unfold Term.plug; rw [rawLNumSub]; rfl
  rw [eq] at e
  apply streePrefix wf sys a _ e
  have h := srepNum wf sys a (fun n=>ClassTree.roll wf (RawTree.add (u.unroll wf) (f n))) x r
  simpa only [ClassTree.num,ClassTree.unrollRoll,RawTree.add] using h

theorem selectedAddHighLaw (u : ClassTree wf a) (b : {b:I // lt b a})
    (f : ClassTree wf b.val→RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val)) (k x : Term)
    (hk : NumRep (sys.label b.val) k) (hx : Value x)
    (r : ∀ t w,SGlobal wf sys b.val t w→STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) (f t))) (.app x w)) :
    STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) (.high b f))) (.app (.app rawHighFn k) x) := by
  obtain ⟨v,e,hv⟩:=hk
  apply streePrefix wf sys a _ (silentAppL (silentAppR e (f:=rawHighFn) (.lam _ _)) x)
  have e₁ := silentBeta CN (.lam (.arr W L) (rawLHigh (.var 1) (.var 0))) hv.1
  have eq₁ : (Term.lam (.arr W L) (rawLHigh (.var 1) (.var 0))).plug v = .lam (.arr W L) (rawLHigh (v.ren (·+1)) (.var 0)) := by
    unfold Term.plug; rw [Term.sub,rawLHighSub]; rfl
  rw [eq₁] at e₁
  apply streePrefix wf sys a _ (silentAppL e₁ x)
  have e₂:=silentBeta (.arr W L) (rawLHigh (v.ren (·+1)) (.var 0)) hx
  have eq₂ : (rawLHigh (v.ren (·+1)) (.var 0)).plug x=rawLHigh v x := by
    unfold Term.plug; rw [rawLHighSub,termSubRen,termSubId]; rfl
  rw [eq₂] at e₂
  apply streePrefix wf sys a _ e₂
  have h:=srepHigh wf sys b.property (fun t=>ClassTree.roll wf (RawTree.add (u.unroll wf) (f t))) v x ⟨v,.refl _,hv⟩ r
  simpa only [ClassTree.high,ClassTree.unrollRoll,RawTree.add] using h

/-- Selected operational addition theorem. The pending zero handler is
actually evaluated to its represented value; numerical/high callbacks
are the literal delayed constructor functions. -/
theorem selectedAddRep (u v : ClassTree wf a) (x y : Term) (hx : STree wf sys a u x) (hy : STree wf sys a v y) :
    STree wf sys a (ClassTree.add wf u v) (rawLAdd x y) := by
  obtain ⟨xv,xe,xhv,xr⟩:=(streeEq wf sys a u x).mp hx
  let answer : LAnswer wf sys a (fun c _=>SGlobal wf sys c) L := {
    kind:=LG _ _
    zero:=x, succ:=rawSuccFn, num:=rawNumFn, high:=rawHighFn
    zeroV:=xv,succV:=rawSuccFn,numV:=rawNumFn,highV:=rawHighFn
    zeroEval:=xe,succEval:=.refl _,numEval:=.refl _,highEval:=.refl _
    zeroValue:=xhv,succValue:=.lam _ _,numValue:=.lam _ _,highValue:=.lam _ _
    rep:=fun t z=>STree wf sys a (ClassTree.roll wf (RawTree.add (u.unroll wf) t)) z
    closePrefix:=fun e r=>streePrefix wf sys a _ e r
    zeroLaw:=by simpa [RawTree.add] using ((streeEq wf sys a u xv).mpr ⟨xv,.refl _,xhv,xr⟩)
    succLaw:=selectedAddSuccLaw wf sys u
    numLaw:=selectedAddNumLaw wf sys u
    highLaw:=selectedAddHighLaw wf sys u }
  exact streeFold wf sys a v y hy answer

#print axioms selectedAddRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
