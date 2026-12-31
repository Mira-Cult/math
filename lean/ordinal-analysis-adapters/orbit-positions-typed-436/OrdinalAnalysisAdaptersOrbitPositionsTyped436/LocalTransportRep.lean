import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalTransportSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeLaws
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalFoldContract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- The induction premise for mutual maps: only a strict lower-class
reverse direction may be invoked at a high node. -/
def LowerMapRep (a : I) (back : Term) : Prop := ∀ b,lt b a→∀ k,NumRep (sys.label b) k→
    ∀ t x,STree wf sys b t x→STree wf sys b t (.app (.app back k) x)

def LowerExtractRep (a : I) (o : sys.Occ) : Prop := ∀ b,lt b a→∀ t p k,NumRep (sys.label b) k→
    SLocal wf sys b o t p→STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 (sys.package o)) k) p)

def LowerVectorRep (a : I) (o : sys.Occ) : Prop := ∀ b,lt b a→∀ t x,STree wf sys b t x→
    SLocal wf sys b o t (.app (fieldAt (.arr L PL) 2 (sys.package o)) x)

/-- Exact selected high branch transport, using only strictly lower
reverse maps, source vector creation and target extraction. -/
theorem localHighTransportRep (a b : I) (hba : lt b a) (source target : sys.Occ) (hbo : lt b (sys.tag target))
    (nodeTarget : NodeWitness g (sys.package target)) (back k f : Term)
    (rback : LowerMapRep wf sys a back) (rextract : LowerExtractRep wf sys a target) (rvec : LowerVectorRep wf sys a source)
    (hk : NumRep (sys.label b) k) (hf : Value f) (t : ClassTree wf b→ClassTree wf a)
    (r : ∀ u p,SLocal wf sys b source u p→STree wf sys a (t u) (.app f p)) :
    STree wf sys a (ClassTree.high wf hba t)
      (.app (.app (rawLocalHigh (sys.package source) (sys.package target) back) k) f) := by
  obtain ⟨v,e,hv⟩:=hk
  refine streePrefix wf sys a _ (rawLocalHighRun _ _ _ _ _ _ e hv.1 hf) ?_
  apply nodeWitnessHigh wf sys nodeTarget hba target hbo t v _ ⟨v,.refl _,hv⟩ (.lam _ _)
  intro u p hp
  obtain ⟨w,we,wv,wr⟩:=(slocalEq wf sys b target u p).mp hp
  refine streePrefix wf sys a _ (silentAppR we (.lam _ _)) ?_
  refine streePrefix wf sys a _ (rawTransportCallbackRun _ _ _ _ _ _ wv) ?_
  exact r u _ (rvec b hba _ _ (rback b hba v ⟨v,.refl _,hv⟩ u _ (rextract b hba u w v ⟨v,.refl _,hv⟩ ((slocalEq wf sys b target u w).mpr ⟨w,.refl _,wv,wr⟩))))

/-- The actual localMap at one grade preserves the represented class.
Its assumptions are exactly the source local-fold law at this grade,
the concrete node constructors in the target, and lower-only reverse,
extract and vector laws. This is the induction step for the mutual
transport table, not a claim that those laws have already been closed. -/
theorem localMapTransportRep (a : I) (source target : sys.Occ)
    (ht : ∀ b,lt b a→lt b (sys.tag target))
    (nodeTarget : NodeWitness g (sys.package target)) (back : Term)
    (rback : LowerMapRep wf sys a back) (rextract : LowerExtractRep wf sys a target) (rvec : LowerVectorRep wf sys a source)
    (fold : ∀ (t : ClassTree wf a) x,STree wf sys a t x→∀ R (h:LAnswer wf sys a (fun c _=>SLocal wf sys c source) R),
      h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package source)) R) (h.handlers wf sys ++ [x])))
    (t : ClassTree wf a) (x : Term) (r : STree wf sys a t x) :
    STree wf sys a t (.app (rawLocalMap (sys.package source) (sys.package target) back) x) := by
  obtain ⟨v,e,hv,kr⟩:=(streeEq wf sys a t x).mp r
  have r' : STree wf sys a t v := (streeEq wf sys a t v).mpr ⟨v,.refl _,hv,kr⟩
  refine streePrefix wf sys a _ (rawLocalMapRun _ _ _ _ _ e hv) ?_
  let m:=sys.package target
  have z' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt L 8 m') rawLZero := by
    cases h with
    | intro vv cc aa rr ss ff σ h=>exact nodeZeroField vv cc aa rr ss ff σ h
  have s' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt (.arr L L) 7 m') rawSuccFn := by
    cases h with
    | intro vv cc aa rr ss ff σ h=>exact nodeSuccField vv cc aa rr ss ff σ h
  have n' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt (.arr (.arr CN L) L) 6 m') rawNumFn := by
    cases h with
    | intro vv cc aa rr ss ff σ h=>exact nodeNumField vv cc aa rr ss ff σ h
  have z:=z' nodeTarget
  have s:=s' nodeTarget
  have n:=n' nodeTarget
  let h : LAnswer wf sys a (fun c _=>SLocal wf sys c source) L := {
    kind:=LG _ _
    zero:=fieldAt L 8 m, succ:=fieldAt (.arr L L) 7 m, num:=fieldAt (.arr (.arr CN L) L) 6 m
    high:=rawLocalHigh (sys.package source) m back
    zeroV:=rawLZero,succV:=rawSuccFn,numV:=rawNumFn,highV:=rawLocalHigh (sys.package source) m back
    zeroEval:=z,succEval:=s,numEval:=n,highEval:=.refl _
    zeroValue:=.gen _ _,succValue:=.lam _ _,numValue:=.lam _ _,highValue:=.lam _ _
    rep:=fun t x=>STree wf sys a (ClassTree.roll wf t) x
    closePrefix:=fun e r=>streePrefix wf sys a _ e r
    zeroLaw:=by exact srepZero wf sys a
    succLaw:=by intro t x rx; simpa only [ClassTree.succ,ClassTree.unrollRoll] using rawSuccFnRep wf sys a _ x rx
    numLaw:=by intro f x hv rx; simpa only [ClassTree.num,ClassTree.unrollRoll] using rawNumFnRep wf sys a (fun n=>ClassTree.roll wf (f n)) x hv rx
    highLaw:=by
      intro b f k x hk hx rx
      simpa only [ClassTree.high,ClassTree.unrollRoll] using localHighTransportRep wf sys a b.val b.property source target (ht b.val b.property) nodeTarget back k x rback rextract rvec hk hx
        (fun t=>ClassTree.roll wf (f t)) rx }
  have q:=fold t v r' L h
  change STree wf sys a (ClassTree.roll wf (t.unroll wf)) _ at q
  rw [ClassTree.rollUnroll] at q
  exact q

#print axioms localHighTransportRep
#print axioms localMapTransportRep
end NativeLongAsk.IterativeCollapseTerms.Abstract
