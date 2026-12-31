import NativeOracleStep
import NativeCPSRuntime

namespace NativeQuery.NativeChronologicalRuntime
open NativeLongAsk NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics NativeQuery.NativeStreamTrace
open NativeQuery.NativeAnnotationErasure NativeQuery.NativeCPSRuntime
open NativeQuery.NativeChronologicalOracle NativeQuery.NativePrefixNumerics
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Pure.Online (saved)

def replyPrefix (r : Nat→Nat) (i : Nat) : List Nat := List.ofFn (fun j : Fin i=>r j)
def PrefixOK (p : PR 2) (r : Nat→Nat) (i : Nat) : Prop :=
  ∀ n, n+1<i → test p (r (n+1)) (r n)=1

def State (p : PR 2) (r : Nat→Nat) (i : Nat) (s : Term) : Prop :=
  PrefixOK p r i ∧ ShapeNumValue (saved (replyPrefix r i)) s

def Failure (p : PR 2) (r : Nat→Nat) (j : Nat) (u : Term) : Prop :=
  2≤j ∧ PrefixOK p r (j-1) ∧ test p (r (j-1)) (r (j-2))≠1 ∧ ShapeNumRep (j-2) u

theorem prefixLength (r : Nat→Nat) (i : Nat) : (replyPrefix r i).length=i := List.length_ofFn
theorem prefixAppendEq (r : Nat→Nat) (i : Nat) :
    replyPrefix r (i+1)=replyPrefix r i++[r i] := by
  rw [replyPrefix,List.ofFn_succ_last]
  rfl

theorem prefixLookupEq (r : Nat→Nat) (i a : Nat) (ha : a<i) :
    Aperture.Cache.lookup (replyPrefix r i) a=r a := by
  simp [Aperture.Cache.lookup,replyPrefix,ha]

theorem nextOK (p : PR 2) (r : Nat→Nat) (i : Nat) (h : PrefixOK p r i) :
    PrefixOK p r (i+1) ↔ Aperture.Pure.Online.ok (test p) (replyPrefix r i) (r i) := by
  unfold Aperture.Pure.Online.ok
  rw [prefixLength]
  cases i with
  | zero => simp [PrefixOK]
  | succ i =>
    rw [show i+1-1=i by omega,prefixLookupEq r (i+1) i (by omega)]
    constructor
    · intro e
      exact Or.inr (e i (by omega))
    · intro e
      intro n hn
      rcases e with e|e
      · omega
      by_cases en : n=i
      · simpa [en] using e
      · exact h n (by omega)

theorem oneStepPrefix (p : PR 2) (r : Nat→Nat) (i : Nat) {s k : Term}
    (hs : State p r i s) (vk : Value k) :
    (∃ s', Pending (State p r (i+1)) s' ∧
      RunsTo r i (applyC (rawOneStep p) s k) (i+1) (applyC k (NativeLongAsk.numeral 0) s')) ∨
    ∃ u, Failure p r (i+1) u ∧ RunsTo r i (applyC (rawOneStep p) s k) (i+1) u := by
  have h := rawOneStepResult p (replyPrefix r i) r hs.2 vk
  dsimp only at h
  simp only [prefixLength] at h
  by_cases e : Aperture.Pure.Online.ok (test p) (replyPrefix r i) (r i)
  · rw [ite_eq_left e] at h
    obtain ⟨u,s',hu,eu,hnum⟩ := h
    rw [←prefixAppendEq] at hnum
    obtain ⟨v,hv,hn⟩ := hnum.reduce
    exact .inl ⟨s',⟨v,hv,hn.value,(nextOK p r i hs.1).mpr e,hn⟩,⟨u,hu,eu⟩⟩
  · rw [ite_eq_right e] at h
    obtain ⟨u,hu,hn⟩ := h
    have hi : i≠0 := by
      intro h0
      apply e
      exact Or.inl (by rw [prefixLength,h0])
    have hlt : i-1<i := by omega
    have eb : test p (r i) (r (i-1))≠1 := by
      intro htest
      apply e
      exact Or.inr (by rw [prefixLength,prefixLookupEq r i (i-1) hlt,htest])
    refine .inr ⟨u,⟨by omega,?_,?_,?_⟩,⟨u,hu,rfl⟩⟩
    · simpa using hs.1
    · simpa [show i+1-2=i-1 by omega] using eb
    · simpa [show i+1-2=i-1 by omega] using hn

#print axioms oneStepPrefix

def FillExec (p : PR 2) (r : Nat→Nat) (n : Nat) (m : Term) : Prop :=
  ∀ i s k, State p r i s → Value k →
    (∃ v s', Pending (ShapeNumValue 0) v ∧ Pending (State p r (i+n)) s' ∧
      RunsTo r i (applyC m s k) (i+n) (applyC k v s')) ∨
    ∃ j u, i≤j ∧ j≤i+n ∧ Failure p r j u ∧ RunsTo r i (applyC m s k) j u

theorem FillExec.congr {p r n m m'} (h : FillExec p r n m) (e : shape m'=shape m) :
    FillExec p r n m' := by
  intro i s k hi hk
  rcases h i s k hi hk with ⟨v,s',hv,hs',ht⟩|⟨j,u,hij,hjn,hF,ht⟩
  · exact .inl ⟨v,s',hv,hs',ht.congr (by simp [applyC,shape,e]) rfl⟩
  · exact .inr ⟨j,u,hij,hjn,hF,ht.congr (by simp [applyC,shape,e]) rfl⟩

theorem FillExec.prepend {p r n m m'} (h : FillExec p r n m)
    (e : ∀ i, RunsTo r i m' i m) : FillExec p r n m' := by
  intro i s k hi hk
  have ev := ((e i).appL s).appL k
  rcases h i s k hi hk with ⟨v,s',hv,hs',ht⟩|⟨j,u,hij,hjn,hF,ht⟩
  · exact .inl ⟨v,s',hv,hs',ev.trans ht⟩
  · exact .inr ⟨j,u,hij,hjn,hF,ev.trans ht⟩

theorem fillZero (p : PR 2) (r : Nat→Nat) :
    FillExec p r 0 (etaRaw (NativeLongAsk.numeral 0)) := by
  intro i s k hi hk
  exact .inl ⟨_,_,Pending.introValue (.gen _ _) (canonicalNumValue 0).shapeRep,
    Pending.introValue hi.2.value hi,
    etaDispatch (RunsTo.refl _ _ _) (.gen _ _) hi.2.value hk⟩

theorem rawOneStepSub (p : PR 2) (e : Nat→Term) :
    (rawOneStep p).sub e=rawOneStep p := by
  simp [rawOneStep,Term.sub,rawOneBodySub,Term.upSub,Term.ren]

def stepConst (p : PR 2) : Term := .lam CN (rawOneStep p)

theorem stepConstApply (p : PR 2) {v : Term} (hv : Value v) :
    Silent (.app (stepConst p) v) (rawOneStep p) := by
  simpa [stepConst,Term.plug,rawOneStepSub] using silentBeta CN (rawOneStep p) hv

theorem oneStepFill (p : PR 2) (r : Nat→Nat) : FillExec p r 1 (rawOneStep p) := by
  intro i s k hi hk
  rcases oneStepPrefix p r i hi hk with ⟨u,hu,ht⟩|⟨u,hf,ht⟩
  · exact .inl ⟨_,u,Pending.introValue (.gen _ _) (canonicalNumValue 0).shapeRep,hu,ht⟩
  · exact .inr ⟨i+1,u,by omega,by omega,hf,ht⟩

theorem fillSucc {p : PR 2} {r : Nat→Nat} {n : Nat} {m : Term} (h : FillExec p r n m) :
    FillExec p r (n+1) (bindRaw m (stepConst p)) := by
  intro i s k hi hk
  have ht := bindDispatch (r:=r) (i:=i) (m:=m) (f:=stepConst p) hi.2.value hk
  rcases h i s (kRaw (stepConst p) k) hi (.lam _ _) with ⟨v,s',hv,hs',ht'⟩|⟨j,u,hij,hjn,hF,ht'⟩
  · obtain ⟨v',ev,hv',_⟩ := hv
    obtain ⟨s'',es,hs'',hS⟩ := hs'
    have hrun := ht.trans (ht'.trans (kDispatchPending ev hv' es hs''))
    have hstep : FillExec p r 1 (.app (stepConst p) v') :=
      (oneStepFill p r).prepend (fun _ => RunsTo.ofSilent (stepConstApply p hv'))
    rcases hstep (i+n) s'' k hS hk with ⟨w,z,hw,hz,hzrun⟩|⟨j,u,hij,hjn,hF,hjr⟩
    · exact .inl ⟨w,z,hw,by simpa [Nat.add_assoc] using hz,
        by simpa [Nat.add_assoc] using hrun.trans hzrun⟩
    · exact .inr ⟨j,u,by omega,by omega,hF,hrun.trans hjr⟩
  · exact .inr ⟨j,u,hij,by omega,hF,ht.trans ht'⟩

#print axioms fillZero
#print axioms fillSucc


theorem kRawSub (f k : Term) (e : Nat→Term) :
    (kRaw f k).sub e=kRaw (f.sub e) (k.sub e) := by
  simp only [kRaw,Term.sub,termSubLift]
  rfl

theorem bindRawSub (m f : Term) (e : Nat→Term) :
    (bindRaw m f).sub e=bindRaw (m.sub e) (f.sub e) := by
  simp only [bindRaw,Term.sub,termSubLift,kRawSub]
  rfl

theorem stepConstSub (p : PR 2) (e : Nat→Term) :
    (stepConst p).sub e=stepConst p := by simp [stepConst,Term.sub,rawOneStepSub]

def rawFillStep (p : PR 2) : Term :=
  .lam (NativeQuery.AddressedTypeTranslation.M CN) (bindRaw (.var 0) (stepConst p))

theorem rawFillStepApply (p : PR 2) {v : Term} (hv : Value v) :
    Silent (.app (rawFillStep p) v) (bindRaw v (stepConst p)) := by
  simpa [rawFillStep,Term.plug,bindRawSub,stepConstSub,Term.sub] using
    silentBeta (NativeQuery.AddressedTypeTranslation.M CN) (bindRaw (.var 0) (stepConst p)) hv

theorem fillIteration (p : PR 2) (r : Nat→Nat) (n : Nat) :
    ∃ v, ValueIteration (rawFillStep p) n (etaRaw (NativeLongAsk.numeral 0)) v ∧
      Value v ∧ FillExec p r n v := by
  induction n with
  | zero => exact ⟨_,.zero _ (.lam _ _),.lam _ _,fillZero p r⟩
  | succ n ih =>
    obtain ⟨v,hv,hV,hF⟩ := ih
    exact ⟨bindRaw v (stepConst p),.succ hv (rawFillStepApply p hV) (.lam _ _),
      .lam _ _,fillSucc hF⟩

theorem fillIterTerm (p : PR 2) (r : Nat→Nat) {n : Nat} {count : Term}
    (h : ShapeNumRep n count) :
    FillExec p r n (.app (.app (.spec count (NativeQuery.AddressedTypeTranslation.M CN)) (rawFillStep p))
      (etaRaw (NativeLongAsk.numeral 0))) := by
  obtain ⟨v,hv,hV,hF⟩ := fillIteration p r n
  obtain ⟨u,hu,eu⟩ := shapeNumEliminate h _ (.lam _ _) (.lam _ _) hv
  exact hF.prepend (fun i=>⟨u,fromSilent hu,eu⟩)

#print axioms fillIteration
#print axioms fillIterTerm


def fillIter (p : PR 2) (count : Term) : Term :=
  .app (.app (.spec count (NativeQuery.AddressedTypeTranslation.M CN)) (rawFillStep p))
      (etaRaw (NativeLongAsk.numeral 0))

def rawFill (p : PR 2) (l : Term) : Term :=
  .lam CN (.lam CN (applyC
    (fillIter p (rawBinary missing ((l.ren (·+1)).ren (·+1)) (.var 1))) (.var 1) (.var 0)))

theorem etaRawSub (v : Term) (e : Nat→Term) :
    (etaRaw v).sub e=etaRaw (v.sub e) := by
  simp only [etaRaw,Term.sub,termSubLift]
  rfl

theorem rawFillStepSub (p : PR 2) (e : Nat→Term) :
    (rawFillStep p).sub e=rawFillStep p := by
  simp [rawFillStep,Term.sub,bindRawSub,stepConstSub,Term.upSub]

theorem fillIterSub (p : PR 2) (count : Term) (e : Nat→Term) :
    (fillIter p count).sub e=fillIter p (count.sub e) := by
  simp [fillIter,Term.sub,rawFillStepSub,etaRawSub,canonicalNumeralSub]

theorem rawFillSub (p : PR 2) (l : Term) (e : Nat→Term) :
    (rawFill p l).sub e=rawFill p (l.sub e) := by
  simp only [rawFill,applyC,Term.sub,fillIterSub,rawBinarySub,termSubLift]
  rfl

theorem rawFillApply (p : PR 2) (l : Term) {s k : Term} (hs : Value s) (hk : Value k) :
    Silent (applyC (rawFill p l) s k) (applyC (fillIter p (rawBinary missing l s)) s k) := by
  let b := Term.lam CN (applyC
    (fillIter p (rawBinary missing ((l.ren (·+1)).ren (·+1)) (.var 1))) (.var 1) (.var 0))
  let b' := applyC (fillIter p (rawBinary missing (l.ren (·+1)) (s.ren (·+1)))) (s.ren (·+1)) (.var 0)
  have eq : b.plug s=.lam CN b' := by
    simp only [b,b',Term.plug,applyC,Term.sub,fillIterSub,rawBinarySub,termSubLift]
    rw [termSubRen,termSubId]
    rfl
  have h1 := silentBeta CN b hs
  rw [eq] at h1
  have h2 := silentBeta CN b' hk
  have eq' : b'.plug k=applyC (fillIter p (rawBinary missing l s)) s k := by
    simp [b',Term.plug,applyC,Term.sub,fillIterSub,rawBinarySub,termSubRen,termSubId]
  rw [eq'] at h2
  exact silentTrans (silentAppL h1 k) h2

theorem rawFillRun (p : PR 2) (r : Nat→Nat) {l : Term} {n : Nat} (hl : ShapeNumRep n l)
    (i : Nat) {s k : Term} (hs : State p r i s) (hk : Value k) :
    (∃ v s', Pending (ShapeNumValue 0) v ∧ Pending (State p r (max i n)) s' ∧
      RunsTo r i (applyC (rawFill p l) s k) (max i n) (applyC k v s')) ∨
    ∃ j u, i≤j ∧ j≤max i n ∧ Failure p r j u ∧ RunsTo r i (applyC (rawFill p l) s k) j u := by
  have hm := rawBinaryRep missing hl hs.2.rep
  rw [missingOK,prefixLength] at hm
  have h := fillIterTerm p r hm i s k hs hk
  have e : i+(n-i)=max i n := by omega
  rw [e] at h
  have ht := RunsTo.ofSilent (r:=r) (i:=i) (rawFillApply p l hs.2.value hk)
  rcases h with ⟨v,s',hv,hS,hr⟩|⟨j,u,hij,hjn,hF,hr⟩
  · exact .inl ⟨v,s',hv,hS,ht.trans hr⟩
  · exact .inr ⟨j,u,hij,hjn,hF,ht.trans hr⟩

#print axioms rawFillApply
#print axioms rawFillRun


open NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders NativeQuery.AddressedTypeTranslation

theorem fillShape {g κ Γ} (p : PR 2) (l : Tm g κ Γ CN) :
    shape (fill p l).term=shape (rawFill p l.term) := by
  let K := C CN
  let Δ := K::CN::Γ
  let s : Tm g κ Δ CN := Tm.var 1 rfl
  let k : Tm g κ Δ K := Tm.var 0 rfl
  let count := binaryN missing ((l.weak CN).weak K) s
  let A := M CN
  have hA := mKind (cnKind g (context g κ))
  let step : Tm g κ Δ (.arr A A) := Tm.lam hA
    (bind (Tm.var 0 rfl) (Tm.lam (cnKind _ _) (oneStep p)) (cnKind _ _) (cnKind _ _))
  let init : Tm g κ Δ A := eta (NativeChurchBuilders.numeral 0) (cnKind _ _)
  let m := NativeChurchBuilders.iterate count hA step init
  have ec : count.term=rawBinary missing ((l.term.ren (·+1)).ren (·+1)) (.var 1) := by
    unfold count
    rw [binaryNTerm]
    rfl
  have es : shape step.term=shape (rawFillStep p) := by
    unfold step rawFillStep
    simp only [Tm.lam,shape]
    rw [bindShape]
    simp only [Tm.var,oneStepTerm,stepConst]
  have ei : shape init.term=shape (etaRaw (NativeLongAsk.numeral 0)) := by
    unfold init
    rw [etaShape,numeralBuilderTerm]
  have em : shape m.term=shape (fillIter p (rawBinary missing ((l.term.ren (·+1)).ren (·+1)) (.var 1))) := by
    simp [m,NativeChurchBuilders.iterate,Tm.app,Tm.spec,shape,fillIter,ec,es,ei]
  change shape (.lam CN (.lam K (applyC m.term s.term k.term))) = shape (rawFill p l.term)
  simp only [shape,rawFill,applyC,em,s,k,Tm.var]

theorem fillRun {g κ Γ} (p : PR 2) (r : Nat→Nat) (l : Tm g κ Γ CN) {n}
    (hl : ShapeNumRep n l.term) (i : Nat) {s k : Term} (hs : State p r i s) (hk : Value k) :
    (∃ v s', Pending (ShapeNumValue 0) v ∧ Pending (State p r (max i n)) s' ∧
      RunsTo r i (applyC (fill p l).term s k) (max i n) (applyC k v s')) ∨
    ∃ j u, i≤j ∧ j≤max i n ∧ Failure p r j u ∧ RunsTo r i (applyC (fill p l).term s k) j u := by
  have e : shape (applyC (fill p l).term s k) = shape (applyC (rawFill p l.term) s k) := by
    simp [applyC,shape,fillShape]
  rcases rawFillRun p r hl i hs hk with ⟨v,s',hv,hS,hr⟩|⟨j,u,hij,hjn,hF,hr⟩
  · exact .inl ⟨v,s',hv,hS,hr.congr e rfl⟩
  · exact .inr ⟨j,u,hij,hjn,hF,hr.congr e rfl⟩

#print axioms fillShape
#print axioms fillRun


def readAt (a : Term) : Term :=
  .lam CN (.lam CN (applyC (.var 0)
    (rawBinary prefixLookup ((a.ren (·+1)).ren (·+1)) (.var 1)) (.var 1)))

def rawRead (a : Term) : Term := .lam CN (readAt (a.ren (·+1)))

theorem readAtSub (a : Term) (e : Nat→Term) :
    (readAt a).sub e=readAt (a.sub e) := by
  simp only [readAt,applyC,Term.sub,rawBinarySub,termSubLift]
  rfl

theorem rawReadSub (a : Term) (e : Nat→Term) :
    (rawRead a).sub e=rawRead (a.sub e) := by
  simp only [rawRead,Term.sub,readAtSub,termSubLift]

theorem rawReadApply (a : Term) {v : Term} (hv : Value v) :
    Silent (.app (rawRead a) v) (readAt a) := by
  simpa [rawRead,Term.plug,readAtSub,termSubRen,termSubId] using
    silentBeta CN (readAt (a.ren (·+1))) hv

theorem readAtApply (a : Term) {s k : Term} (hs : Value s) (hk : Value k) :
    Silent (applyC (readAt a) s k) (applyC k (rawBinary prefixLookup a s) s) := by
  let b := Term.lam CN (applyC (.var 0) (rawBinary prefixLookup ((a.ren (·+1)).ren (·+1)) (.var 1)) (.var 1))
  let b' := applyC (.var 0) (rawBinary prefixLookup (a.ren (·+1)) (s.ren (·+1))) (s.ren (·+1))
  have e : b.plug s=.lam CN b' := by
    simp only [b,b',Term.plug,Term.sub,applyC,rawBinarySub,termSubLift]
    rw [termSubRen,termSubId]
    rfl
  have h1 := silentBeta CN b hs
  rw [e] at h1
  have h2 := silentBeta CN b' hk
  have e' : b'.plug k=applyC k (rawBinary prefixLookup a s) s := by
    simp [b',applyC,Term.plug,Term.sub,rawBinarySub,termSubRen,termSubId]
  rw [e'] at h2
  exact silentTrans (silentAppL h1 k) h2

theorem readAtRun (p : PR 2) (r : Nat→Nat) {a : Term} {n : Nat}
    (ha : ShapeNumRep n a) {j : Nat} (hn : n<j) {s k : Term}
    (hs : State p r j s) (hk : Value k) :
    ∃ v, Pending (ShapeNumValue (r n)) v ∧
      RunsTo r j (applyC (readAt a) s k) j (applyC k v s) := by
  have h := rawBinaryRep prefixLookup ha hs.2.rep
  rw [lookupOK _ n (by rw [prefixLength]; exact hn),prefixLookupEq r j n hn] at h
  obtain ⟨v,hv,hV⟩ := h.reduce
  exact ⟨_,⟨v,hv,hV.value,hV⟩,RunsTo.ofSilent (readAtApply a hs.2.value hk)⟩

def rawOracle (p : PR 2) : Term :=
  .lam CN (bindRaw (rawFill p (rawSucc (.var 0))) (rawRead (.var 0)))

theorem rawOracleApply (p : PR 2) {a : Term} (ha : Value a) :
    Silent (.app (rawOracle p) a) (bindRaw (rawFill p (rawSucc a)) (rawRead a)) := by
  simpa [rawOracle,Term.plug,bindRawSub,rawFillSub,rawSuccSub,rawReadSub,Term.sub] using
    silentBeta CN (bindRaw (rawFill p (rawSucc (.var 0))) (rawRead (.var 0))) ha

theorem rawSuccShapeRep {n : Nat} {a : Term} (ha : ShapeNumRep n a) :
    ShapeNumRep (n+1) (rawSucc a) := by
  obtain ⟨v,hv,e⟩ := ha
  exact ⟨_,rawSuccRep v hv,by simp [rawSucc,shape,shapeRen,shapeTyRen,e]⟩

theorem rawOracleRun (p : PR 2) (r : Nat→Nat) {a : Term} {n : Nat}
    (ha : ShapeNumValue n a) :
    PendingExec r (State p r) (Failure p r) (ShapeNumValue (r n)) (.app (rawOracle p) a) := by
  intro i s k _ hk hs
  have hstart := ((RunsTo.ofSilent (r:=r) (i:=i) (rawOracleApply p ha.value)).appL s).appL k
  have hbind := bindDispatch (r:=r) (i:=i) (m:=rawFill p (rawSucc a)) (f:=rawRead a) hs.2.value hk
  let k' := kRaw (rawRead a) k
  have hfill := rawFillRun p r (rawSuccShapeRep ha.rep) i hs (Value.lam _ _ : Value k')
  rcases hfill with ⟨v,s',hv,hs',ht⟩|⟨j,u,_,_,hf,ht⟩
  · obtain ⟨v',ev,hV,_⟩ := hv
    obtain ⟨s'',es,hS,hstate⟩ := hs'
    have hdisp := kDispatchPending (r:=r) (i:=max i (n+1)) (f:=rawRead a) (k:=k) ev hV es hS
    have hread := ((RunsTo.ofSilent (r:=r) (i:=max i (n+1)) (rawReadApply a hV)).appL s'').appL k
    obtain ⟨w,hw,hwr⟩ := readAtRun p r ha.rep (show n<max i (n+1) by omega) hstate hk
    exact ⟨_,.inl ⟨w,s'',hw,.introValue hS hstate,hstart.trans (hbind.trans (ht.trans (hdisp.trans (hread.trans hwr))))⟩⟩
  · exact ⟨j,.inr ⟨u,hf,hstart.trans (hbind.trans ht)⟩⟩

#print axioms rawOracleRun


theorem oracleShape {g κ Γ} (p : PR 2) :
    shape (oracle (g:=g) (κ:=κ) (Γ:=Γ) p).term=shape (rawOracle p) := by
  let K := C CN
  let Δ := K::CN::CN::CN::Γ
  let k : Tm g κ Δ K := Tm.var 0 rfl
  let s : Tm g κ Δ CN := Tm.var 1 rfl
  let i : Tm g κ Δ CN := Tm.var 3 rfl
  let read : Tm g κ (CN::Γ) (.arr CN (M CN)) := Tm.lam (cnKind _ _) (Tm.lam (cnKind _ _) (Tm.lam (cKind (cnKind _ _))
    (Tm.app (Tm.app k (binaryN prefixLookup i s)) s)))
  let addr : Tm g κ (CN::Γ) CN := Tm.var 0 rfl
  have er : shape read.term=shape (rawRead (.var 0)) := by
    simp only [read,rawRead,readAt,Tm.app,Tm.lam,applyC,shape,Term.ren]
    rfl
  have ea : (succNum addr).term=rawSucc (.var 0) := succNumTerm addr
  change shape (.lam CN (bind (fill p (succNum addr)) read (cnKind _ _) (cnKind _ _)).term)
    = shape (rawOracle p)
  change Shape.lam (shape (bind (fill p (succNum addr)) read (cnKind _ _) (cnKind _ _)).term) =
    Shape.lam (shape (bindRaw (rawFill p (rawSucc (.var 0))) (rawRead (.var 0))))
  apply congrArg Shape.lam
  rw [bindShape]
  simp only [bindRaw,kRaw,shape,shapeRen,fillShape,er,ea]

theorem oracleRun {g κ Γ} (p : PR 2) (r : Nat→Nat) {a : Term} {n : Nat}
    (ha : ShapeNumValue n a) :
    PendingExec r (State p r) (Failure p r) (ShapeNumValue (r n))
      (.app (oracle (g:=g) (κ:=κ) (Γ:=Γ) p).term a) := by
  intro i s k hs hk hS
  have e : shape (applyC (.app (oracle (g:=g) (κ:=κ) (Γ:=Γ) p).term a) s k)=
      shape (applyC (.app (rawOracle p) a) s k) := by simp [applyC,shape,oracleShape]
  obtain ⟨j,hj⟩ := rawOracleRun p r ha i s k hs hk hS
  refine ⟨j,?_⟩
  rcases hj with ⟨v,s',hv,hstate,ht⟩|⟨u,hF,ht⟩
  · exact .inl ⟨v,s',hv,hstate,ht.congr e rfl⟩
  · exact .inr ⟨u,hF,ht.congr e rfl⟩

#print axioms oracleShape
#print axioms oracleRun


def keepK (m : Term) : Term := .lam CN (.lam CN ((m.ren (·+1)).ren (·+1)))
def rawFinal (p : PR 2) : Term :=
  .lam CN (.lam CN (applyC (rawFill p (rawSucc (rawSucc (.var 1)))) (.var 0) (keepK (.var 1))))

theorem keepKSub (m : Term) (e : Nat→Term) :
    (keepK m).sub e=keepK (m.sub e) := by
  simp only [keepK,Term.sub,termSubLift]

theorem finalShape {g κ Γ} (p : PR 2) :
    shape (finalK (g:=g) (κ:=κ) (Γ:=Γ) p).term=shape (rawFinal p) := by
  let Δ := CN::CN::Γ
  let s : Tm g κ Δ CN := Tm.var 0 rfl
  let m : Tm g κ Δ CN := Tm.var 1 rfl
  let nextK : Tm g κ Δ (C CN) :=
    Tm.lam (cnKind _ _) (Tm.lam (cnKind _ _) (Tm.var 3 rfl))
  change shape (.lam CN (.lam CN (applyC (fill p (succNum (succNum m))).term s.term nextK.term))) =
    shape (rawFinal p)
  simp [shape,applyC,rawFinal,fillShape,succNumTerm,m,s,nextK,Tm.lam,Tm.var,keepK,Term.ren]
  rfl

theorem rawFinalDispatch (p : PR 2) (r : Nat→Nat) {i : Nat} {m s M S : Term}
    (hm : Silent m M) (hM : Value M) (hs : Silent s S) (hS : Value S) :
    RunsTo r i (applyC (rawFinal p) m s) i
      (applyC (rawFill p (rawSucc (rawSucc M))) S (keepK M)) := by
  obtain ⟨u,hu,eu⟩ := pendingBeta (r:=r) (i:=i) (a:=CN) (b:=CN)
    (t:=applyC (rawFill p (rawSucc (rawSucc (.var 1)))) (.var 0) (keepK (.var 1))) hm hM hs hS
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨v,hv,?_⟩
  rw [ev,eu]
  -- Turn shape substitution into the exact term substitution that
  -- respects the raw helpers' checked substitution lemmas.
  let e : Nat→Term := fun | 0=>S | 1=>M | n+2=>.var n
  have he : doublePlug M S=shape ∘ e := by
    funext n
    cases n with
    | zero=>rfl
    | succ n=>cases n <;> rfl
  rw [he,←shapeSub]
  simp [e,applyC,Term.sub,rawFillSub,rawSuccSub,keepKSub]

theorem finalKFailure {g κ Γ} (p : PR 2) (r : Nat→Nat) (i n : Nat)
    {m s : Term} (hm : Pending (ShapeNumValue n) m) (hs : Pending (State p r i) s)
    (hbad : test p (r (n+1)) (r n)≠1) :
    ∃ j u, Failure p r j u ∧ RunsTo r i
      (applyC (finalK (g:=g) (κ:=κ) (Γ:=Γ) p).term m s) j u := by
  obtain ⟨M,hM,vM,rM⟩ := hm
  obtain ⟨S,hS,vS,rS⟩ := hs
  have h := rawFinalDispatch p r (i:=i) hM vM hS vS
  have e : shape (applyC (finalK (g:=g) (κ:=κ) (Γ:=Γ) p).term m s)
      = shape (applyC (rawFinal p) m s) := by simp [shape,applyC,finalShape]
  have hfill := rawFillRun p r (rawSuccShapeRep (rawSuccShapeRep rM.rep)) i rS (Value.lam _ _ : Value (keepK M))
  rcases hfill with ⟨v,s',_,hstate,_⟩|⟨j,u,_,_,hf,ht⟩
  · obtain ⟨_,_,_,hr⟩ := hstate
    exact False.elim (hbad (hr.1 n (by omega)))
  · exact ⟨j,u,hf,(h.congr e rfl).trans ht⟩

#print axioms finalShape
#print axioms finalKFailure

end NativeQuery.NativeChronologicalRuntime
