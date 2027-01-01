import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSeedSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLiftRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedClassReclass
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawShapeSeeds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open Abstract

variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I)) (e : Encoding I)
variable {g : Nat} (sys : RawOccurrences (Tags I) beforeTag g)

/-- Source seed provenance at a real generated node. The successor's
saved child and every numerical child of the limit are actual selected
U terms with their corresponding occurrence and literal tag readback. -/
structure SeedRootShape (o : sys.Occ) (seed : Term) : Prop where
  zero : C.kind (sys.tag o).val = .zero → seed=rawLSucc rawLZero
  succ : ∀ b (h : C.kind (sys.tag o).val = .succ b),
    let c : Tags I:=⟨b,(C.succValid (sys.tag o).val b (sys.tag o).property h).1⟩
    ∃ u p,sys.tag p=c ∧ Silent u (rawUPack (sys.package p)) ∧
      NumRep (sys.label c) (rawChildTag u) ∧ seed=rawChildHighIdentity u
  limit : ∀ f (h : C.kind (sys.tag o).val = .limit f),
    ∃ cs,seed=rawLNum (rawSeedChildren cs) ∧ ∀ n k,NumRep n k→
      let c : Tags I:=⟨f n,(C.limitValid (sys.tag o).val f (sys.tag o).property h n).1⟩
      ∃ p,sys.tag p=c ∧ Silent (.app cs k) (rawUPack (sys.package p)) ∧
        NumRep (sys.label c) (rawChildTag (.app cs k))

structure SeedReadData (o : sys.Occ) where
  seed : Term
  rootShape : SeedRootShape C sys o seed
  rootRead : ∀ k,NumRep (sys.label (sys.tag o)) k→
    Silent (.app (fieldAt (.arr CN L) 0 (sys.package o)) k) seed
  lowerRead : ∀ b (hb : beforeTag b (sys.tag o)) k (_hk : NumRep (sys.label b) k),
    ∃ (v : Term) (_ev : Silent k v) (hv : NumValue (sys.label b) v),
      Silent (.app (fieldAt (.arr CN L) 0 (sys.package o)) k)
        (rawChildSeed (rawUPack (sys.package (sys.child o b hb v ⟨v,.refl _,hv⟩))) v)

def ExtractAt (b : Tags I) : Prop := ∀ o,sys.contains o b→∀ t p k,NumRep (sys.label b) k→SLocal wf sys b o t p→
  STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 (sys.package o)) k) p)
def SeedAt (b : Tags I) : Prop := ∀ o,sys.contains o b→∀ k,NumRep (sys.label b) k→
  STree wf sys b (seedFamily C wf e b) (.app (fieldAt (.arr CN L) 0 (sys.package o)) k)

theorem rawSeedHighCallbackRun (u w : Term) (hw : Value w) :
    Silent (.app (rawSeedHighCallback u) w) (rawChildHighApply u (rawChildTag u) w) := by
  unfold rawSeedHighCallback
  have q:=silentBeta W (rawChildHighApply (u.ren (·+1)) (rawChildTag (u.ren (·+1))) (.var 0)) hw
  unfold Term.plug at q
  simp only [rawChildHighApplySub,rawChildTagSub,termSubRen,termSubId,Term.sub] at q
  exact q

theorem rawSeedChildrenRun (f n : Term) (hn : Value n) :
    Silent (.app (rawSeedChildren f) n) (rawChildSeed (.app f n) (rawChildTag (.app f n))) := by
  unfold rawSeedChildren
  have q:=silentBeta CN (rawChildSeed (.app (f.ren (·+1)) (.var 0)) (rawChildTag (.app (f.ren (·+1)) (.var 0)))) hn
  unfold Term.plug at q
  simp only [rawChildSeedSub,rawChildTagSub,Term.sub,termSubRen,termSubId] at q
  exact q

/-- Root seed theorem, using only strictly lower-class extraction,
lifting and seed laws. No same-class transport or copy is needed. -/
theorem rootSeedRep (b : Tags I) (D : ∀ o,SeedReadData C sys o) (V : ∀ o,Value (sys.package o))
    (E : ∀ c,beforeTag c b→ExtractAt wf sys c) (Lw : ∀ c,beforeTag c b→LiftPackageAt wf sys c)
    (S : ∀ c,beforeTag c b→SeedAt C wf e sys c) (o : sys.Occ) (ho : sys.tag o=b) :
    STree wf sys b (seedFamily C wf e b) (D o).seed := by
  subst b
  let b:=sys.tag o
  have shape:SeedRootShape C sys o (D o).seed:=(D o).rootShape
  change STree wf sys b (seedFamily C wf e b) (D o).seed
  rw [seedFamilyEq C wf e]
  unfold seedAt
  split
  · rename_i hk
    rw [shape.zero hk]
    exact srepSucc wf sys b _ _ (srepZero wf sys b)
  · rename_i tag hk
    have shape := shape.succ tag hk
    let c : Tags I:=⟨tag,(C.succValid b.val tag b.property hk).1⟩
    have hcb : beforeTag c b:=(C.succValid b.val tag b.property hk).2
    obtain ⟨u,p,hp,hu,ht,hs⟩:=shape
    rw [hs]
    apply srepHigh wf sys hcb _ _ _ ht
    intro t w hw
    obtain ⟨wv,we,wval,wr⟩:=(sglobalEq wf sys c t w).mp hw
    apply streePrefix wf sys b _ (silentAppR we (.lam _ _))
    apply streePrefix wf sys b _ (rawSeedHighCallbackRun u wv wval)
    apply streePrefix wf sys b _ (silentAppL (silentSpec hu L) _)
    apply streePrefix wf sys b _ (rawChildHighRead _ (rawChildTag u) wv (V p))
    have contain : sys.contains p c:=.inl hp
    have ext:=E c hcb p contain t _ _ ht (wr p contain)
    have lifted:=Lw c hcb p contain t _ ext
    exact selectedReclass wf sys (tagLowerInc e hcb) _ _ lifted
  · rename_i f hk
    have shape := shape.limit f hk
    obtain ⟨cs,hseed,hchildren⟩:=shape
    rw [hseed]
    apply srepNum wf sys b _ _
    intro n k hk'
    obtain ⟨v,ve,vv⟩:=hk'
    let c : Tags I:=⟨f n,(C.limitValid b.val f b.property hk n).1⟩
    have hcb : beforeTag c b:=(C.limitValid b.val f b.property hk n).2
    obtain ⟨p,hp,hu,htag⟩:=hchildren n v ⟨v,.refl _,vv⟩
    apply streePrefix wf sys b _ (silentAppR ve (.lam _ _))
    apply streePrefix wf sys b _ (rawSeedChildrenRun cs v vv.1)
    apply streePrefix wf sys b _ (silentAppL (silentSpec hu L) _)
    apply streePrefix wf sys b _ (rawChildSeedRead _ (rawChildTag (.app cs v)) (V p))
    have contain : sys.contains p c:=.inl hp
    have r:=S c hcb p contain _ htag
    have l:=Lw c hcb p contain _ _ r
    exact selectedReclass wf sys (tagLowerInc e hcb) _ _ l

/-- Extend root seed correctness to all containing occurrences by their
actual dependent strict child recursion, using the already established
lift at this one class and only the lower-class root seed premises. -/
theorem seedAtOfData (b : Tags I) (D : ∀ o,SeedReadData C sys o) (V : ∀ o,Value (sys.package o))
    (E : ∀ c,beforeTag c b→ExtractAt wf sys c) (Lw : ∀ c,beforeTag c b→LiftPackageAt wf sys c)
    (S : ∀ c,beforeTag c b→SeedAt C wf e sys c) (Lb : LiftPackageAt wf sys b) : SeedAt C wf e sys b := by
  intro o
  induction o using (rawOccurrenceWF sys wf).induction with
  | h o ih=>
    intro ho k hk
    rcases ho with eq|lt
    · apply streePrefix wf sys b _ (by simpa [eq] using (D o).rootRead k (by simpa [eq] using hk))
      exact rootSeedRep C wf e sys b D V E Lw S o eq
    · obtain ⟨v,ev,hv,run⟩:=(D o).lowerRead b lt k hk
      have hvrep:NumRep (sys.label b) v:=⟨v,.refl _,hv⟩
      apply streePrefix wf sys b _ run
      let p:=sys.child o b lt v hvrep
      apply streePrefix wf sys b _ (rawChildSeedRead _ v (V p))
      have hp:=sys.childContains o b lt v hvrep
      exact Lb p hp _ _ (ih p (sys.childLess o b lt v hvrep) hp v hvrep)

#print axioms rootSeedRep
#print axioms seedAtOfData
end NativeLongAsk.IterativeCollapseTerms
