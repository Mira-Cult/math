import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualPackCoordinateRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualExtractRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.VectorCopyInduction
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedSeedRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
variable (wf : WellFounded (@beforeTag I)) {g : Nat} (R : Nat→Nat→Nat)
variable (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
local notation "sys" => actualOccurrences C q g R e S hq

/-- All semantic operations at one class, proved simultaneously by
strict class induction and a nested occurrence-root induction. -/
structure ActualClassSemantic (b : Tags I) : Prop where
  fold : LocalFoldAt wf sys b
  lift : LiftPackageAt wf sys b
  extract : ExtractAt wf sys b
  vecCopy : ∀ o,(sys).contains o b→VectorCoordinateAt wf sys b o ∧ CopyCoordinateAt wf sys b o
  pack : PackCoordinateAt wf sys b
  seed : SeedAt C wf e sys b

theorem classTagTrans (e : Encoding I) {a b c : Tags I} (h : beforeTag a b) (k : beforeTag b c) : beforeTag a c :=
  tagTrans e a.property b.property c.property h k

theorem containedLower {a b : Tags I} {o : (sys).Occ} (h : beforeTag a b) (ho : (sys).contains o b) : beforeTag a ((sys).tag o) := by
  rcases ho with h'|h'
  · change o.tag=b at h'
    change beforeTag a o.tag
    rw [h']; exact h
  · exact classTagTrans e h h'

include agree
/-- No circular operation law is assumed: local fold/lift at b is
obtained from strictly smaller packs; extraction at b is root-inductive;
vector and copy at b are root-inductive; transport at b uses lower maps;
pack at b then follows. Seeds use the actual saved children. The two
remaining inputs below are *syntactic readback data* of the generated
package fields, not semantic correctness assumptions. -/
theorem actualClassSemantic (D : ∀ o,FoldData sys o) (SD : ∀ o,SeedReadData C sys o) (b : Tags I) : ActualClassSemantic C e S q hq wf (g:=g) R b := by
  induction b using wf.induction with
  | h b ih=>
    let packLower : ∀ a,beforeTag a b→PackCoordinateAt wf sys a := fun a h=>(ih a h).pack
    have fold : LocalFoldAt wf sys b := actualLocalFoldAtOfData wf sys (classTagTrans e) b packLower D
    have lift : LiftPackageAt wf sys b := liftAtOfLocalFold wf sys (classTagTrans e) b fold
    have extract : ExtractAt wf sys b := actualExtractAt C e S q hq wf R agree b lift
    have vc : ∀ o,(sys).contains o b→VectorCoordinateAt wf sys b o ∧ CopyCoordinateAt wf sys b o :=
      vectorCopyAtClass wf sys b (fun o ho a h=>containedLower C e S q hq R h ho) (fun o=>o.witness)
        (fun o ho k hk=>⟨1,by decide,actualContainsRep C e S q hq R agree o b ho k hk⟩) packLower
    have pack : PackCoordinateAt wf sys b := by
      apply actualPackAt C e S q hq wf R agree b extract (fun o ho=>(vc o ho).1)
      intro source target hs ht
      refine {
        labels:=fun _=>rfl
        ns:=source.witness,nt:=target.witness
        sourceLower:=fun a h=>containedLower C e S q hq R h hs
        targetLower:=fun a h=>containedLower C e S q hq R h ht
        es:=?_,et:=?_,vs:=?_,vt:=?_,fs:=?_,ft:=?_ }
      · intro a h t p k hk hp
        exact (ih a h).extract source (.inr (containedLower C e S q hq R h hs)) t p k hk hp
      · intro a h t p k hk hp
        exact (ih a h).extract target (.inr (containedLower C e S q hq R h ht)) t p k hk hp
      · intro a h t x r
        exact ((ih a h).vecCopy source (.inr (containedLower C e S q hq R h hs))).1 t x r
      · intro a h t x r
        exact ((ih a h).vecCopy target (.inr (containedLower C e S q hq R h ht))).1 t x r
      · intro a ha t x r A h
        rcases ha with eq|lt
        · subst a; exact fold source hs t x r A h
        · exact (ih a lt).fold source (.inr (containedLower C e S q hq R lt hs)) t x r A h
      · intro a ha t x r A h
        rcases ha with eq|lt
        · subst a; exact fold target ht t x r A h
        · exact (ih a lt).fold target (.inr (containedLower C e S q hq R lt ht)) t x r A h
    have seed : SeedAt C wf e sys b := seedAtOfData C wf e sys b SD (fun o=>o.witness.value)
      (fun a h=>(ih a h).extract) (fun a h=>(ih a h).lift) (fun a h=>(ih a h).seed) lift
    exact ⟨fold,lift,extract,vc,pack,seed⟩

#print axioms actualClassSemantic
end NativeLongAsk.IterativeCollapseTerms.Abstract
