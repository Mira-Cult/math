import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighApply
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (CTy)
open NativeQuery.NativeSelectedSemantics
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

/-- The actual source comparator's numerical result on represented tags. -/
def TagCompareRep (c : Term) : Prop := ∀ b j bk jk,NumRep (sys.label b) bk→NumRep (sys.label j) jk→
  NumRep (if lt b j then 1 else 0) (.app (.app c bk) jk)

/-- The retained-high input coordinate is transported by the literal
packCoordinate template in the original lexical high-handler. This is
an isolated operation law, not a hypothesis about the collapse fold. -/
def HighPackRep : Prop := ∀ b j o (_hbj : lt b j),sys.contains o j→∀ bk f jk,
  NumRep (sys.label b) bk→Value f→NumRep (sys.label j) jk→∀ t p,
  SLocal wf sys b o t p→Value p→SGlobal wf sys b t (highInputPack g bk f jk (sys.package o) p)

theorem sglobalAt (b : I) (t : ClassTree wf b) (w : Term) (r : SGlobal wf sys b t w) (o : sys.Occ) (ho : sys.contains o b) :
    SLocal wf sys b o t (rawWApply w (sys.package o)) := by
  obtain ⟨v,e,_,h⟩:=(sglobalEq wf sys b t w).mp r
  exact slocalPrefix wf sys b o t (rawWApplyPrefix e) (h o ho)

theorem collapseHighSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed) (P : HighPackRep wf sys)
    (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term) (b : I) (bk f : Term) (hb : NumRep (sys.label b) bk) (hf : Value f)
    (ts : ClassTree wf b→∀ j,ClassTree wf j)
    (hr : ∀ t w,SGlobal wf sys b t w→CollapseFunctionRep wf sys (ts t) (.app f w)) :
    CollapseFunctionRep wf sys (fun j=>if h : lt b j then ClassTree.high wf h (fun t=>ts t j)
      else ClassTree.num wf (fun n=>ts (Nat.rec (ClassTree.one wf b) (fun _ t=>ts t b) n) j))
      (.app (.app (collapseHigh c).term bk) f) := by
  rw [collapseHighRaw]
  obtain ⟨bv,be,bvr⟩:=hb
  apply collapseFunctionPrefix wf sys _ (silentAppL (silentAppR be (.lam _ _)) f)
  let body : Term := .lam CN (rawWAbstract (rawHighBody g (lexShift (((c.term.ren (·+1)).ren (·+1)).ren (·+1)))))
  have ep:=telescopePending [CN,HighF] [bv,f] [bv,f] body rfl
    (EvalFields.cons (.refl _) bvr.1 (.cons (.refl _) hf .nil))
  refine ⟨body.sub (env [f,bv]),ep,.lam _ _,?_⟩
  intro j jk hj
  obtain ⟨jv,je,jvr⟩:=hj
  apply sglobalPrefix wf sys j _ (silentAppR je (.lam _ _))
  have e:=rawHighApply c bv f jv bvr.1 hf jvr.1
  rw [collapseHighRaw] at e
  have endp:=silentCancel (silentAppL ep jv) e (.gen _ _)
  apply sglobalPrefix wf sys j _ endp
  rw [sglobalEq wf sys]
  refine ⟨highAtW g c.term bv f jv,.refl _,.gen _ _,?_⟩
  intro o ho
  apply slocalPrefix wf sys j o _ (highAtWApply g c.term bv f jv _ (F.packageValue o))
  unfold rawHighAt
  apply F.vecRep j o ho
  let m:=(sys.package o)
  have br : NumRep (sys.label b) bv:=⟨bv,.refl _,bvr⟩
  have jr : NumRep (sys.label j) jv:=⟨jv,.refl _,jvr⟩
  have rcmp:=hc b j bv jv br jr
  let z:=diagonalAt PL L m bv f jv
  let x:=retainAt PL L m bv f jv (highPendingPack g bv f jv m)
  have ech:=rawChooseLazyRun L (.app (.app c.term bv) jv) z x rcmp
  by_cases hbj:lt b j
  · simp only [hbj,dite_true]
    have ech' : Silent (rawChooseLazy L (.app (.app c.term bv) jv) z x) x := by simpa [hbj] using ech
    apply streePrefix wf sys j _ ech'
    unfold x retainAt
    apply F.highRep j b o hbj ho _ bv _ br (.lam _ _)
    intro t p rp
    obtain ⟨pv,pe,pval,pr⟩:=(slocalEq wf sys b o t p).mp rp
    have rpv : SLocal wf sys b o t pv:=(slocalEq wf sys b o t pv).mpr ⟨pv,.refl _,pval,pr⟩
    apply streePrefix wf sys j _ (silentAppR pe (.lam _ _))
    apply streePrefix wf sys j _ (retainCallbackApply m f jv _ pv pval)
    apply F.extractRep j o ho _ _ _ jr
    have hpack:=P b j o hbj ho bv f jv br hf jr t pv rpv pval
    exact sglobalAt wf sys j _ _ (collapseFunctionApply wf sys _ (hr t _ hpack) j jr) o ho
  · simp only [hbj,dite_false]
    have ech' : Silent (rawChooseLazy L (.app (.app c.term bv) jv) z x) z := by simpa [hbj] using ech
    apply streePrefix wf sys j _ ech'
    unfold z diagonalAt
    apply F.numRep j o ho _ _ (.lam _ _)
    intro n k hk
    obtain ⟨kv,ke,kr⟩:=hk
    apply streePrefix wf sys j _ (silentAppR ke (.lam _ _))
    apply streePrefix wf sys j _ (diagonalCallbackApply m bv f jv kv kr.1)
    apply F.extractRep j o ho _ _ _ jr
    let seq : Nat→ClassTree wf b:=Nat.rec (ClassTree.one wf b) (fun _ t=>ts t b)
    have oneR:SGlobal wf sys b (seq 0) (rawWAbstract rawOneBody):=by
      rw [←oneWRaw g]
      exact oneWSelected wf sys seed F b
    have it:=diagonalIterationRep wf sys seq f bv (rawWAbstract rawOneBody) kv n ⟨kv,.refl _,kr⟩ oneR
      (fun i w r=>collapseFunctionApply wf sys _ (hr (seq i) w r) b br)
    exact sglobalAt wf sys j _ _ (collapseFunctionApply wf sys _ (hr (seq n) _ it) j jr) o ho

#print axioms collapseHighSelected
end NativeLongAsk.IterativeCollapseTerms.Abstract
