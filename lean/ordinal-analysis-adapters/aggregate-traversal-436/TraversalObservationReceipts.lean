import TraversalPathExactness

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderSemantic.TraversalTraceHost
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.OrderSemantic.TraversalPath

attribute [local irreducible] sourceI rawMacro canonicalTag canonicalChild tagNumeralPR labelScanPR
def Realizes (t : Term) (v : SValue) : Prop :=
  ∃ u, Silent t u ∧ shape u=.app (realize v) (S.num 0)

theorem Realizes.observe {t : Term} {v : SValue} {tag : Nat} {ns : List Nat}
    (h : Realizes t v) (k : ConstructorOf v tag ns) :
    ∃ u os, Full t os u ∧ replies os=ns ∧ shape u=S.num tag := by
  obtain ⟨u,hs,e⟩ := h
  obtain ⟨w,hw,ew⟩ := k.observed.native u e
  obtain ⟨a,ha,ea⟩ := Full.ofSilent hs
  obtain ⟨b,hb,eb⟩ := Full.ofReplyRun hw
  exact ⟨w,a++b,ha.append hb,by simp [replies,show a.filterMap id=[] from ea,show b.filterMap id=ns from eb],ew⟩

theorem Realizes.child {t : Term} {v w : SValue} {ns : List Nat}
    (h : Realizes t v) (k : ChildOf v ns w) :
    ∃ u os, Full t os u ∧ replies os=ns ∧ shape u=.app (realize w) (S.num 0) := by
  obtain ⟨u,hs,e⟩ := h
  obtain ⟨z,hz,ez⟩ := k.observed.native u e
  obtain ⟨a,ha,ea⟩ := Full.ofSilent hs
  obtain ⟨b,hb,eb⟩ := Full.ofReplyRun hz
  exact ⟨z,a++b,ha.append hb,by simp [replies,show a.filterMap id=[] from ea,show b.filterMap id=ns from eb],ez⟩

theorem iterInj {a b : Nat} (h : iter a (.var 1) (.var 0)=iter b (.var 1) (.var 0)) : a=b := by
  induction a generalizing b with
  | zero => cases b <;> simp [iter] at h ⊢
  | succ a ih =>
    cases b with
    | zero => simp [iter] at h
    | succ b =>
      simp only [iter,Shape.app.injEq,true_and] at h
      exact congrArg Nat.succ (ih h)

theorem numeralShapeInj {a b : Nat} (h : S.num a=S.num b) : a=b := by
  rw [numShape,numShape] at h
  simp only [Shape.gen.injEq,Shape.lam.injEq] at h
  exact iterInj h

theorem tagRepliesZero {v k ns} (h : ConstructorOf v k ns) : ∀ n∈ns,n=0 := by
  cases h <;> simp

theorem andTrue {n : Nat} (p q : PR n) (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.andPR p q).eval xs=1 ↔ p.eval xs=1 ∧ q.eval xs=1 := by
  unfold NativeLongAsk.FinitePlan.Numeric.andPR
  rw [runEq]
  change (if p.eval xs=1 then q.eval xs else 0)=1 ↔ _
  by_cases h:p.eval xs=1 <;> simp [h]

theorem nonzeroTrue {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.nonzeroBit p).eval xs=1 ↔ p.eval xs≠0 := by
  unfold NativeLongAsk.FinitePlan.Numeric.nonzeroBit
  rw [runChoose]
  change (if p.eval xs=0 then 0 else 1)=1 ↔ _
  by_cases h:p.eval xs=0 <;> simp [h]

theorem eqBitTrue {n : Nat} (p q : PR n) (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.eqBit p q).eval xs=1 ↔ p.eval xs=q.eval xs := by
  unfold NativeLongAsk.FinitePlan.Numeric.eqBit
  rw [runEq]
  change (if p.eval xs=q.eval xs then 1 else 0)=1 ↔ _
  by_cases h:p.eval xs=q.eval xs <;> simp [h]

theorem labelPRRun {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.labelReplyPR p).eval xs=labelCode (some (p.eval xs)) :=
  labelReplyPR_run p xs

-- Host-exact numerical tag record fields. 
def tagRecordData (c o : Nat) : Prop :=
  let k := (decode o).1
  let p := (decode o).2
  let s := test (checkStatusPR sourceI) p c
  s≠0 ∧ k≤5 ∧ unary (tagNumeralPR k) (s-1)=1 ∧
    unary labelScanPR p=pack (if k≤1 then [] else [labelCode (some 0)])

theorem testTagExact {n : Nat} (tag v labels : PR n) (xs : Fin n→Nat) :
      (testTag tag v labels).eval xs=1 ↔ tag.eval xs≤5 ∧
      unary (tagNumeralPR (tag.eval xs)) (v.eval xs)=1 ∧
      labels.eval xs=pack (if tag.eval xs≤1 then [] else [labelCode (some 0)]) := by
  unfold testTag
  simp only [runEq,runConstant]
  have casesTag : tag.eval xs=0 ∨ tag.eval xs=1 ∨ tag.eval xs=2 ∨
      tag.eval xs=3 ∨ tag.eval xs=4 ∨ tag.eval xs=5 ∨ 5<tag.eval xs := by omega
  rcases casesTag with h|h|h|h|h|h|h
  all_goals try rw [h]
  all_goals simp only [Nat.reduceEqDiff,eq_self,ite_true,ite_false,show 0≤5 from by decide, show 1≤5 from by decide, show 2≤5 from by decide, show 3≤5 from by decide, show 4≤5 from by decide, show 5≤5 from by decide, show 0≤1 from by decide, show 1≤1 from by decide, show ¬2≤1 from by decide, show ¬3≤1 from by decide, show ¬4≤1 from by decide, show ¬5≤1 from by decide, true_and,andTrue,eqBitTrue,
    runOne,wordCons,runInc,runPair,zeroLabel,labelPRRun,pack,
    show (PR.zero:PR n).eval xs=0 from rfl]
  all_goals try exact and_comm
  · have h0 : tag.eval xs≠0 := by omega
    have h1 : tag.eval xs≠1 := by omega
    have h2 : tag.eval xs≠2 := by omega
    have h3 : tag.eval xs≠3 := by omega
    have h4 : tag.eval xs≠4 := by omega
    have h5 : tag.eval xs≠5 := by omega
    have hh : ¬tag.eval xs≤5 := by omega
    simp only [h0,h1,h2,h3,h4,h5,ite_false,hh,false_and,
      show (PR.zero:PR n).eval xs=0 from rfl,Nat.reduceEqDiff]

theorem proj0Host (a b : Nat) : (PR.proj 0:PR 2).eval (cons a (cons b Fin.elim0))=a := rfl
theorem proj1Host (a b : Nat) : (PR.proj 1:PR 2).eval (cons a (cons b Fin.elim0))=b := rfl

theorem tagRecordExact (c o : Nat) : test tagAccept o c=1 ↔ tagRecordData c o := by
  unfold test tagAccept tagRecordData
  rw [andTrue,nonzeroTrue,testTagExact]
  simp only [TraversalPath.status,runTwo,runOne,runFirst,runSecond,runPred,proj0Host,proj1Host]

theorem tagCanonicalExists (t : Term) (v : SValue) (h : Realizes t v)
    {tag : Nat} {ns : List Nat} (k : ConstructorOf v tag ns) :
    ∃ o, test canonicalTag o (code t)=1 := by
  obtain ⟨u,os,run,eo,eu⟩ := h.observe k
  obtain ⟨p,hp,el⟩ := checkedComplete run
  unfold canonicalTag
  apply leastAcceptExists
  refine ⟨encode tag (rawWord p),(tagRecordExact _ _).mpr ?_⟩
  unfold tagRecordData
  simp only [decoded,checkStatusExact,hp,Nat.add_sub_cancel]
  refine ⟨Nat.succ_ne_zero _,?_,(tagNumeralExact _ _).mpr eu,?_⟩
  · cases k <;> decide
  · rw [labelScanExact]
    change pack ((rowLabels p).filter (fun x=>decide (x≠0))).reverse=_
    rw [←el,labelProjection,eo]
    cases k <;> rfl

theorem labelListInj {a b : List Nat}
    (h : a.map (fun n=>labelCode (some n))=b.map (fun n=>labelCode (some n))) : a=b := by
  induction a generalizing b with
  | nil=>cases b <;> simp_all
  | cons x a ih=>
    cases b with
    | nil=>simp at h
    | cons y b=>
      simp only [List.map_cons,List.cons.injEq,labelCode_inj,Option.some.injEq] at h
      rw [h.1,ih h.2]

theorem tagCorrect {t : Term} {v : SValue} {o tag : Nat} {ns : List Nat}
    (r : Realizes t v) (k : ConstructorOf v tag ns)
    (h : test canonicalTag o (code t)=1) : (decode o).1=tag := by
  have he := (tagRecordExact _ _).mp ((leastAcceptExact tagAccept _ _).mp (show test (leastAccept tagAccept) o (code t)=1 from by simpa only [canonicalTag] using h)).1
  obtain ⟨p,hp⟩ := rawWordSurj (decode o).2
  unfold tagRecordData at he
  dsimp only at he
  rw [←hp,checkStatusExact,labelScanExact] at he
  cases hc : check sourceI (code t) p with
  | none=>simp [hc] at he
  | some out =>
    simp only [hc,Nat.add_sub_cancel] at he
    obtain ⟨_,range,shapeCheck,labelsCheck⟩ := he
    obtain ⟨u,os,run,eu,el⟩ := checkedSound hc
    rw [←eu] at shapeCheck
    have eshape := (tagNumeralExact _ _).mp shapeCheck
    have elabel : replies os=(if (decode o).1≤1 then [] else [0]) := by
      change pack ((rowLabels p).filter (fun x=>decide (x≠0))).reverse=_ at labelsCheck
      rw [←el,labelProjection] at labelsCheck
      have eq := congrArg unpack labelsCheck
      rw [unpack_pack,unpack_pack,←List.map_reverse] at eq
      have e : (replies os).reverse.map (fun n=>labelCode (some n))=
          (if (decode o).1≤1 then [] else [0]).map (fun n=>labelCode (some n)) := by
        by_cases h : (decode o).1≤1 <;> simpa [h] using eq
      have ex := congrArg List.reverse (labelListInj e)
      by_cases h : (decode o).1≤1 <;> simpa [h] using ex
    obtain ⟨w,ws,ref,er,ew⟩ := r.observe k
    have uv := Full.tagUnique run ref (S.nativeValue (numValue _) eshape)
      (S.nativeValue (numValue _) ew)
      (fun n hn=>by rw [elabel] at hn; split at hn <;> simp_all)
      (fun n hn=>tagRepliesZero k n (er ▸ hn))
    have e := congrArg shape uv.1
    rw [eshape,ew] at e
    exact numeralShapeInj e

#print axioms Realizes.observe
#print axioms Realizes.child
#print axioms tagRecordExact
#print axioms tagCanonicalExists
#print axioms tagCorrect
end NativeLongAsk.OrderSemantic.TraversalPathHost

set_option autoImplicit false
set_option maxHeartbeats 70000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderSemantic.TraversalTraceHost
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.OrderSemantic.TraversalPath

attribute [local irreducible] sourceI rawMacro canonicalTag canonicalChild tagNumeralPR labelScanPR

theorem allConsHost {n : Nat} (p : PR n) (ps : List (PR n)) (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.allPR (p::ps)).eval xs=1 ↔ p.eval xs=1 ∧ (NativeLongAsk.FinitePlan.Numeric.allPR ps).eval xs=1 := by rw [NativeLongAsk.FinitePlan.Numeric.allPR,andTrue]
theorem allNilHost {n : Nat} (xs : Fin n→Nat) :
    (NativeLongAsk.FinitePlan.Numeric.allPR ([]:List (PR n))).eval xs=1 := rfl

def childLabels (arity index : Nat) : List Nat := if arity=1 then [1] else [1,index]
def childKey (q arity index : Nat) := encode q (encode arity index)

end NativeLongAsk.OrderSemantic.TraversalPathHost

set_option autoImplicit false
set_option maxHeartbeats 70000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderSemantic.TraversalTraceHost
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.OrderSemantic.TraversalPath

attribute [local irreducible] sourceI rawMacro canonicalTag canonicalChild tagNumeralPR labelScanPR

theorem lastLabelEval {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    (lastLabelPR p).eval xs=unary (lastLabelPR (.proj 0)) (p.eval xs) := by
  unfold lastLabelPR unary
  rw [rowLabelEval,rowLabelEval]
  congr 1
attribute [local irreducible] lastLabelPR

def childRecordData (q arity index p : Nat) : Prop :=
  test (checkStatusPR sourceI) p q≠0 ∧ unary Aperture.PRA.Rows.widthCode p≠0 ∧
  unary labelScanPR p=pack (((childLabels arity index).reverse).map (fun n=>labelCode (some n))) ∧
  unary (lastLabelPR (.proj 0)) p≠0

theorem childRecordExact (q arity index p : Nat) :
    test childAccept p (childKey q arity index)=1 ↔ childRecordData q arity index p := by
  unfold test childAccept childRecordData childKey
  simp only [allConsHost,allNilHost,and_true,nonzeroTrue,eqBitTrue,TraversalPath.status,
    runTwo,runOne,runFirst,runSecond,runEq,runConstant,proj0Host,proj1Host,decoded,lastLabelEval]
  by_cases h:arity=1
  · simp only [h,ite_true,childLabels,List.reverse_cons,List.reverse_nil,List.nil_append,
       List.map_cons,List.map_nil,wordCons,runInc,runPair,oneLabel,labelPRRun,runConstant,runOne,runFirst,runSecond,proj0Host,proj1Host,decoded,List.append_nil,pack,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  · simp only [h,ite_false,childLabels,List.reverse_cons,List.reverse_nil,List.nil_append,
       List.map_cons,List.map_nil,List.cons_append,wordCons,runInc,runPair,oneLabel,labelPRRun,runConstant,runOne,runFirst,runSecond,proj0Host,proj1Host,decoded,List.append_nil,pack,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]

theorem labelsFromPath {p : Path} {os : List (Option Nat)} (h : os.map labelCode=rowLabels p)
    {ns : List Nat} (e : unary labelScanPR (rawWord p)=pack (ns.reverse.map (fun n=>labelCode (some n)))) :
    replies os=ns := by
  rw [labelScanExact] at e
  change pack ((rowLabels p).filter (fun x=>decide (x≠0))).reverse=_ at e
  rw [←h,labelProjection,←List.map_reverse] at e
  have eq := congrArg unpack e
  rw [unpack_pack,unpack_pack] at eq
  have eq' := congrArg List.reverse (labelListInj eq)
  simpa using eq'

theorem lastLabelFromReplies {os : List (Option Nat)} {p : Path}
    (e : os.map labelCode=rowLabels p) (h : EndsReply os) :
    unary (lastLabelPR (.proj 0)) (rawWord p)≠0 := by
  obtain ⟨pre,n,eq⟩ := h
  rw [eq,List.map_append] at e
  have pn : p≠[] := by intro z; simp [z,rowLabels] at e
  rw [lastLabelExact p pn]
  have hlast := congrArg List.getLast? e
  have he : rx (p.getLast pn)=labelCode (some n) := by
    simpa [rowLabels,List.getLast?_eq_some_getLast pn] using hlast.symm
  rw [he]
  intro hz
  have hbad := (labelCode_zero_iff _).mp hz
  contradiction

theorem endsReplyFromLast {os : List (Option Nat)} {p : Path}
    (e : os.map labelCode=rowLabels p) (hn : p≠[])
    (h : unary (lastLabelPR (.proj 0)) (rawWord p)≠0) : EndsReply os := by
  have on : os≠[] := by intro z; simp [z,rowLabels] at e; exact hn e
  have el : labelCode (os.getLast on)=rx (p.getLast hn) := by
    have x := congrArg List.getLast? e
    simp [List.getLast?_eq_some_getLast on,List.getLast?_eq_some_getLast hn,rowLabels] at x
    exact x
  have ne : os.getLast on≠none := by
    intro hz; rw [hz,labelCode_none] at el
    apply h
    rw [lastLabelExact p hn]
    exact el.symm
  cases er : os.getLast on with
  | none=>exact (ne er).elim
  | some n =>
    refine ⟨os.dropLast,n,?_⟩
    rw [←er,List.dropLast_concat_getLast on]

theorem childCanonicalExists (t : Term) (v w : SValue) (arity index : Nat)
    (r : Realizes t v) (h : ChildOf v (childLabels arity index) w) :
    ∃ p, test canonicalChild p (childKey (code t) arity index)=1 := by
  obtain ⟨u,os,trace,eo,eu⟩ := r.child h
  have ne : replies os≠[] := by rw [eo]; unfold childLabels;split <;> simp
  obtain ⟨s,pre,run,eq,ends,hs⟩ := trace.cutLastReply ne
  obtain ⟨p,hp,el⟩ := checkedComplete run
  unfold canonicalChild
  apply leastAcceptExists
  refine ⟨rawWord p,(childRecordExact _ _ _ _).mpr ?_⟩
  have pn : p≠[] := by
    intro z
    simp [z,rowLabels] at el
    subst pre
    exact ne (eq.symm ▸ rfl)
  refine ⟨by rw [checkStatusExact,hp]; exact Nat.succ_ne_zero _,by rw [widthNat]; simpa using pn,?_,lastLabelFromReplies el ends⟩
  rw [labelScanExact]
  change pack ((rowLabels p).filter (fun x=>decide (x≠0))).reverse=_
  rw [←el,labelProjection,eq,eo,←List.map_reverse]

theorem childCorrect {t : Term} {v w : SValue} {arity index p : Nat}
    (r : Realizes t v) (h : ChildOf v (childLabels arity index) w)
    (hp : test canonicalChild p (childKey (code t) arity index)=1) :
    ∃ u, code u=test (checkStatusPR sourceI) p (code t)-1 ∧ Realizes u w := by
  have hc := (childRecordExact _ _ _ _).mp ((leastAcceptExact childAccept _ _).mp (show test (leastAccept childAccept) _ _=1 from by simpa only [canonicalChild] using hp)).1
  obtain ⟨path,hpath⟩ := rawWordSurj p
  unfold childRecordData at hc
  rw [←hpath,checkStatusExact,widthNat] at hc
  cases e : check sourceI (code t) path with
  | none=>simp [e] at hc
  | some out =>
    simp only [e] at hc
    obtain ⟨_,ne,labels,last⟩ := hc
    have pn : path≠[] := by simpa using ne
    obtain ⟨u,os,trace,eu,el⟩ := checkedSound e
    have eq := labelsFromPath el labels
    have ends := endsReplyFromLast el pn last
    obtain ⟨z,ps,ref,eref,ez⟩ := r.child h
    have hs := trace.childPrefix ref (eq.trans eref.symm) ends
    refine ⟨u,?_,z,hs,ez⟩
    rw [←hpath,checkStatusExact,e,Nat.add_sub_cancel,eu]

#print axioms childCanonicalExists
#print axioms childCorrect
end NativeLongAsk.OrderSemantic.TraversalPathHost
