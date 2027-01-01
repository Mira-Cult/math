import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCopyCoordinate
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalFoldProof
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics

theorem rawCopyHighRun (m k f v : Term) (ke : Silent k v) (kv : Value v) (fv : Value f) :
    Silent (.app (.app (rawCopyHigh PL L m) k) f)
      (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 m) v) (rawCopyCallback PL L m v f)) := by
  have e:=telescopePending [CN,.arr W L] [k,f] [v,f]
    (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 (m.ren (·+2))) (.var 1))
      (rawCopyCallback PL L (m.ren (·+2)) (.var 1) (.var 0))) rfl (.cons ke kv (.cons (.refl _) fv .nil))
  simp only [Term.sub,fieldAt,rawPackageFieldSub PL L _ 3 _ _ (by decide),rawCopyCallbackSub,termSubRen] at e
  have eq : (fun i=>env [v,f].reverse (i+2))=Term.var:=rfl
  rw [eq,termSubId] at e
  exact e

theorem rawCopyCallbackRun (m k f p : Term) (hp : Value p) :
    Silent (.app (rawCopyCallback PL L m k f) p) (.app f (rawPackCoordinateAt PL L m p k)) := by
  unfold rawCopyCallback
  have e:=silentBeta PL (.app (f.ren (·+1)) (rawPackCoordinateAt PL L (m.ren (·+1)) (.var 0) (k.ren (·+1)))) hp
  unfold Term.plug at e
  simp only [Term.sub,rawPackCoordinateSub,termSubRen,termSubId] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

def CopyCoordinateAt (b : I) (o : sys.Occ) : Prop := ∀ t x,STree wf sys b t x→∀ k,NumRep (sys.label b) k→
    SLocal wf sys b o t (rawWApply (rawCopyCoordinate x k) (sys.package o))

def VectorCoordinateAt (b : I) (o : sys.Occ) : Prop := ∀ t x,STree wf sys b t x→
    SLocal wf sys b o t (.app (fieldAt (.arr L PL) 2 (sys.package o)) x)

theorem copyHighRep (a b : I) (hba : lt b a) (o : sys.Occ) (hb : lt b (sys.tag o))
    (node : NodeWitness g (sys.package o)) (pack : PackCoordinateAt wf sys b)
    (t : ClassTree wf b→ClassTree wf a) (k f : Term) (hk : NumRep (sys.label b) k) (hf : Value f)
    (r : ∀ u w,SGlobal wf sys b u w→STree wf sys a (t u) (.app f w)) :
    STree wf sys a (ClassTree.high wf hba t) (.app (.app (rawCopyHigh PL L (sys.package o)) k) f) := by
  obtain ⟨v,e,hv⟩:=hk
  refine streePrefix wf sys a _ (rawCopyHighRun _ _ _ _ e hv.1 hf) ?_
  apply nodeWitnessHigh wf sys node hba o hb t v _ ⟨v,.refl _,hv⟩ (.lam _ _)
  intro u p hp
  obtain ⟨w,we,wv,wr⟩:=(slocalEq wf sys b o u p).mp hp
  refine streePrefix wf sys a _ (silentAppR we (.lam _ _)) ?_
  refine streePrefix wf sys a _ (rawCopyCallbackRun _ _ _ _ wv) ?_
  exact r u _ (pack o (.inr hb) u w v ⟨v,.refl _,hv⟩ ((slocalEq wf sys b o u w).mpr ⟨w,.refl _,wv,wr⟩))

/-- Copy at one occurrence uses only lower-class global pack and the
current occurrence's already established vector operation. This is the
second half of the same-class/root lexicographic induction. -/
theorem copyCoordinateRepAt (a : I) (o : sys.Occ) (hlo : ∀ b,lt b a→lt b (sys.tag o))
    (node : NodeWitness g (sys.package o))
    (contains : ∀ k,NumRep (sys.label a) k→∃ n, n≠0 ∧ NumRep n (.app (fieldAt (.arr CN CN) 10 (sys.package o)) k))
    (vec : VectorCoordinateAt wf sys a o) (pack : ∀ b,lt b a→PackCoordinateAt wf sys b) :
    CopyCoordinateAt wf sys a o := by
  intro t x r k hk
  let m:=sys.package o
  apply slocalPrefix wf sys a o t (rawCopyApply m x k node.value)
  obtain ⟨n,hn,hnr⟩:=contains k hk
  refine slocalPrefix wf sys a o t (rawChooseLazyRun PL _ _ _ hnr) ?_
  simp only [hn,ite_false]
  apply vec
  have z' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt L 8 m') rawLZero := by
    cases h with | intro vv cc aa rr ss ff σ h=>exact nodeZeroField vv cc aa rr ss ff σ h
  have s' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt (.arr L L) 7 m') rawSuccFn := by
    cases h with | intro vv cc aa rr ss ff σ h=>exact nodeSuccField vv cc aa rr ss ff σ h
  have n' {m' : Term} (h : NodeWitness g m') : Silent (fieldAt (.arr (.arr CN L) L) 6 m') rawNumFn := by
    cases h with | intro vv cc aa rr ss ff σ h=>exact nodeNumField vv cc aa rr ss ff σ h
  let answer : LAnswer wf sys a (fun c _=>SGlobal wf sys c) L := {
    kind:=LG _ _
    zero:=fieldAt L 8 m,succ:=fieldAt (.arr L L) 7 m,num:=fieldAt (.arr (.arr CN L) L) 6 m,high:=rawCopyHigh PL L m
    zeroV:=rawLZero,succV:=rawSuccFn,numV:=rawNumFn,highV:=rawCopyHigh PL L m
    zeroEval:=z' node,succEval:=s' node,numEval:=n' node,highEval:=.refl _
    zeroValue:=.gen _ _,succValue:=.lam _ _,numValue:=.lam _ _,highValue:=.lam _ _
    rep:=fun t x=>STree wf sys a (ClassTree.roll wf t) x
    closePrefix:=fun e r=>streePrefix wf sys a _ e r
    zeroLaw:=srepZero wf sys a
    succLaw:=by intro t x rx;simpa only [ClassTree.succ,ClassTree.unrollRoll] using rawSuccFnRep wf sys a _ x rx
    numLaw:=by intro f x hv rx;simpa only [ClassTree.num,ClassTree.unrollRoll] using rawNumFnRep wf sys a (fun n=>ClassTree.roll wf (f n)) x hv rx
    highLaw:=by
      intro b f k x hk hx rx
      simpa only [ClassTree.high,ClassTree.unrollRoll] using copyHighRep wf sys a b.val b.property o (hlo b.val b.property) node (pack b.val b.property)
        (fun t=>ClassTree.roll wf (f t)) k x hk hx rx }
  have r' := streeFold wf sys a t x r answer
  change STree wf sys a (ClassTree.roll wf (t.unroll wf)) _ at r'
  rw [ClassTree.rollUnroll] at r'
  exact r'

#print axioms copyHighRep
#print axioms copyCoordinateRepAt
end Abstract
end NativeLongAsk.IterativeCollapseTerms
