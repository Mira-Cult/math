import TraversalPathReceipt
import NativeSourceReceiptExact
import NativeReceiptAlignment
import TraversalObservations
import NativeTerminalTrace

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
open NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeQuery.NativeSourceReceiptExact
open NativeLongAsk.OrderSemantic.TraversalPath
abbrev code := NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode

theorem sourceFlagExact (n : Nat) :
    unary (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source) n=1 ↔ ∃ r : SourceReceipt, sourceCode r=n := by
  rw [←flagSourceEq,actualSyntaxFlagExact]
  change (decSource (treeDecode n)).isSome=true ↔ _
  cases e : decSource (treeDecode n) with
  | none =>
    constructor
    · simp
    · rintro ⟨r,rfl⟩
      simp [sourceCode,tree_roundtrip] at e
  | some r =>
    constructor
    · intro _
      exact ⟨r,by rw [sourceCode,encSource_of_dec e,treeDecode_inverse]⟩
    · intro _;rfl

theorem statusSource (q i c : Nat) :
    Aperture.MarkerAddress.status sourceI q i c =
      if i=c ∧ unary (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source) c=1 ∧
        unary NativeLongAsk.FinitePlan.Numeric.sourceRelPR c=1 ∧ unary NativeLongAsk.FinitePlan.Numeric.leftPR c=q
      then unary NativeLongAsk.FinitePlan.Numeric.leftPR (unary NativeLongAsk.FinitePlan.Numeric.rightPR c)+1 else 0 := by
  have e := NativeQuery.RawSourceOrder.macroModel (X:=Nat) q i c
  rw [show Aperture.MarkerAddress.status sourceI q i c=Aperture.PRA.at3 rawMacro q i c from rfl,e]
  by_cases h : i=c ∧ unary (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source) c=1 ∧
      unary NativeLongAsk.FinitePlan.Numeric.sourceRelPR c=1 ∧ unary NativeLongAsk.FinitePlan.Numeric.leftPR c=q
  · have hm : i=c ∧ Aperture.PRA.at1 (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source) c=Aperture.PRA.O ∧
      Aperture.PRA.at1 NativeLongAsk.FinitePlan.Numeric.sourceRelPR c=Aperture.PRA.O ∧ NativeLongAsk.FinitePlan.Numeric.l c=q := h
    rw [ite_eq_left hm,ite_eq_left h];rfl
  · have hm : ¬(i=c ∧ Aperture.PRA.at1 (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source) c=Aperture.PRA.O ∧
      Aperture.PRA.at1 NativeLongAsk.FinitePlan.Numeric.sourceRelPR c=Aperture.PRA.O ∧ NativeLongAsk.FinitePlan.Numeric.l c=q) := h
    rw [ite_eq_right hm,ite_eq_right h];rfl

theorem acceptedSourceSound {t : Term} {r : Aperture.MarkerAddress.Receipt}
    (h : accepts sourceI (code t) r=true) :
    ∃ u o, Selected t o u ∧ Aperture.MarkerAddress.status sourceI (code t) r.1 r.2=code u+1 ∧
      unary (rowLabel (.proj 0)) (encode r.1 r.2)=labelCode o := by
  have nz : Aperture.MarkerAddress.status sourceI (code t) r.1 r.2≠0 := by
    have hh := h
    simp [accepts] at hh
    exact hh.1
  rw [statusSource] at nz
  split at nz
  next ok =>
    obtain ⟨s,hs⟩ := (sourceFlagExact _).mp ok.2.1
    have good := ok.2.2.1
    rw [←hs,←sourcePrEq,actualSourceExact] at good
    have g : s.ok=true := by simpa [bCode] using good
    have step := SourceReceipt.sound s g
    have f := sourceHead s
    have e : tCode s.before=tCode t := by
      calc
        tCode s.before = rawL (sourceCode s) := f.1.symm
        _ = unary NativeLongAsk.FinitePlan.Numeric.leftPR r.2 := by rw [hs,←leftEq'];rfl
        _ = code t := ok.2.2.2
        _ = tCode t := (termCodeEq t).symm
    have et : s.before=t := (tCode_eq_iff _ _).mp e
    refine ⟨s.after,s.label,et ▸ step,?_,?_⟩
    · rw [statusSource,ite_eq_left ok,←hs,←leftEq',←rightEq']
      change rawL (rawR (sourceCode s))+1=code s.after+1
      rw [f.2.1,termCodeEq]
    · unfold rowLabel unary
      simp only [runOne,PR.eval,cons,Fin.cases_zero,runSecond]
      change rawL (rawR (rawR ((decode (encode r.1 r.2)).2)))=_
      rw [decoded,←hs]
      exact f.2.2
  next _ => exact False.elim (nz rfl)

theorem acceptedSourceComplete {t u : Term} {o : Option Nat} (h : Selected t o u) :
    ∃ r, accepts sourceI (code t) r=true ∧
      Aperture.MarkerAddress.status sourceI (code t) r.1 r.2=code u+1 ∧
      unary (rowLabel (.proj 0)) (encode r.1 r.2)=labelCode o := by
  obtain ⟨s,rfl,rfl,rfl,ok⟩ := NativeQuery.SelectedReceipt.sourceReceipt h
  let n := sourceCode s
  have hflag := (sourceFlagExact n).mpr ⟨s,rfl⟩
  have hrel : unary NativeLongAsk.FinitePlan.Numeric.sourceRelPR n=1 := by
    rw [←sourcePrEq,actualSourceExact,ok];rfl
  have fields := sourceHead s
  have hcode : unary NativeLongAsk.FinitePlan.Numeric.leftPR n=code s.before := by
    rw [←leftEq']
    exact fields.1.trans (termCodeEq _)
  have stat : Aperture.MarkerAddress.status sourceI (code s.before) n n=code s.after+1 := by
    rw [statusSource,ite_eq_left ⟨rfl,hflag,hrel,hcode⟩,←leftEq',←rightEq']
    exact congrArg (·+1) (fields.2.1.trans (termCodeEq _))
  refine ⟨(n,n),?_,stat,?_⟩
  · unfold accepts
    rw [stat]
    simp
    intro c hc
    rw [statusSource,ite_eq_right (fun e=>Nat.ne_of_lt hc e.1.symm)]
  · unfold rowLabel unary
    simp only [runOne,PR.eval,cons,Fin.cases_zero,runSecond]
    change rawL (rawR (rawR ((decode (encode n n)).2)))=_
    rw [decoded]
    exact fields.2.2

#print axioms acceptedSourceSound
#print axioms acceptedSourceComplete
end NativeLongAsk.OrderSemantic.TraversalPathHost

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace NativeLongAsk.OrderSemantic.TraversalTraceHost
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeTerminalTrace
open NativeLongAsk.OrderSemantic

inductive Full : Term → List (Option Nat) → Term → Prop where
  | nil (t) : Full t [] t
  | cons {t u v o os} : Selected t o u → Full u os v → Full t (o::os) v

def replies (os : List (Option Nat)) : List Nat := os.filterMap id

theorem Full.append {t u v a b} (h : Full t a u) (k : Full u b v) : Full t (a++b) v := by
  induction h with
  | nil=>exact k
  | cons hs r ih=>exact .cons hs (ih k)

theorem Full.ofSilent {t u} (h : Silent t u) : ∃ os, Full t os u ∧ replies os=[] := by
  induction h with
  | refl t => exact ⟨[],.nil t,rfl⟩
  | step hs h ih =>
    obtain ⟨os,hr,e⟩ := ih
    exact ⟨none::os,.cons hs hr,e⟩

theorem Full.ofReplyRun {t u ns} (h : NativeReplyRun t ns u) : ∃ os, Full t os u ∧ replies os=ns := by
  induction h with
  | silent h => exact ofSilent h
  | step h s k ih =>
    obtain ⟨os,h1,e1⟩ := ofSilent h
    obtain ⟨ps,h2,e2⟩ := ih
    refine ⟨os++some _::ps,h1.append (.cons s h2),?_⟩
    simp [replies,List.filterMap_append,show os.filterMap id=[] from e1,show ps.filterMap id=_ from e2]

theorem Full.silentOnly {t u os} (h : Full t os u) (e : replies os=[]) : Silent t u := by
  induction h with
  | nil t=>exact .refl t
  | cons s k ih =>
    rename_i t v u o os
    cases o with
    | none => exact .step s (ih e)
    | some n => simp [replies] at e

theorem silentAppend {a b c : Term} (h : Silent a b) (k : Silent b c) : Silent a c := by
  induction h with
  | refl=>exact k
  | step s _ ih=>exact .step s (ih k)

theorem prependReply {a b c : Term} {ns : List Nat}
    (h : Silent a b) (k : NativeReplyRun b ns c) : NativeReplyRun a ns c := by
  cases k with
  | silent k=>exact .silent (silentAppend h k)
  | step k r tail=>exact .step (silentAppend h k) r tail

theorem Full.toReplyRun {t u os} (h : Full t os u) : NativeReplyRun t (replies os) u := by
  induction h with
  | nil t=>exact .silent (.refl t)
  | cons s k ih =>
    rename_i t v u o os
    cases o with
    | none => exact prependReply (.step s (.refl _)) ih
    | some n => exact .step (.refl _) s ih

theorem Full.compatible {t u v os ps} (h : Full t os u) (k : Full t ps v)
    (eq : replies os=replies ps) : Silent u v ∨ Silent v u := by
  induction h generalizing ps v with
  | nil t => exact Or.inl (k.silentOnly eq.symm)
  | cons h hs ih =>
    rename_i t z u o os
    cases k with
    | nil t=>exact Or.inr ((Full.cons h hs).silentOnly eq)
    | cons k ks =>
      rename_i w v p ps
      cases o <;> cases p
      · have e := selectedDet h k
        rw [←e] at ks
        exact ih ks eq
      · exact False.elim (silentReplyExclusive h k)
      · exact False.elim (silentReplyExclusive k h)
      · simp [replies] at eq
        obtain ⟨rfl,e⟩ := eq
        have ee := selectedDet h k
        rw [←ee] at ks
        exact ih ks e

/-- For a child receipt the last step is exactly the last observed reply,
not an arbitrary later silent prefix. -/
def EndsReply (os : List (Option Nat)) := ∃ pre n, os=pre++[some n]

theorem endsReplyTail {o : Option Nat} {os : List (Option Nat)} (h : EndsReply (o::os))
    (ne : os≠[]) : EndsReply os := by
  obtain ⟨pre,n,e⟩ := h
  cases pre with
  | nil=>simp at e; exact (ne e.2).elim
  | cons p pre =>
    simp at e
    exact ⟨pre,n,e.2⟩

theorem endsReplyNonempty {os : List (Option Nat)} (h : EndsReply os) : replies os≠[] := by
  obtain ⟨pre,n,rfl⟩ := h
  simp [replies]

theorem Full.childPrefix {t u v os ps} (h : Full t os u) (k : Full t ps v)
    (eq : replies os=replies ps) (endReply : EndsReply os) : Silent u v := by
  induction h generalizing ps v with
  | nil t=>exact False.elim (endsReplyNonempty endReply rfl)
  | cons h hs ih =>
    rename_i t z u o os
    cases k with
    | nil=>exact False.elim (endsReplyNonempty endReply eq)
    | cons k ks =>
      rename_i w v p ps
      cases o <;> cases p
      · have e:=selectedDet h k
        rw [←e] at ks
        by_cases ne:os=[]
        · subst os
          obtain ⟨pre,n,hpre⟩:=endReply
          cases pre <;> simp_all
        · exact ih ks eq (endsReplyTail endReply ne)
      · exact False.elim (silentReplyExclusive h k)
      · exact False.elim (silentReplyExclusive k h)
      · simp [replies] at eq
        obtain ⟨rfl,e⟩ := eq
        have ee := selectedDet h k
        rw [←ee] at ks
        by_cases ne:os=[]
        · subst os;cases hs;exact ks.silentOnly e.symm
        · exact ih ks e (endsReplyTail endReply ne)

theorem Full.tagUnique {t u v os ps} (h : Full t os u) (k : Full t ps v)
    (hu : NativeLongAsk.Value u) (hv : NativeLongAsk.Value v)
    (ho : ∀ n∈replies os,n=0) (hp : ∀ n∈replies ps,n=0) : u=v ∧ replies os=replies ps := by
  induction h generalizing ps v with
  | nil t=>
    cases k with
    | nil=>exact ⟨rfl,rfl⟩
    | cons s _=>exact False.elim (valueNoStep hu s)
  | cons s r ih =>
    rename_i t z u o os
    cases k with
    | nil=>exact False.elim (valueNoStep hv s)
    | cons k kr =>
      rename_i w v p ps
      cases o <;> cases p
      · have e:=selectedDet s k
        rw [←e] at kr
        exact ih (ps:=ps) kr hu hv ho hp
      · exact False.elim (silentReplyExclusive s k)
      · exact False.elim (silentReplyExclusive k s)
      · rename_i n m
        have en : n=0 := ho _ (by simp [replies])
        have em : m=0 := hp _ (by simp [replies])
        subst n; subst m
        have e:=selectedDet s k
        rw [←e] at kr
        obtain ⟨e,h⟩ := ih kr hu hv (fun n hn=>ho n (List.mem_cons_of_mem _ hn)) (fun n hn=>hp n (List.mem_cons_of_mem _ hn))
        exact ⟨e,congrArg (List.cons 0) h⟩

theorem Full.cutLastReply {t u os} (h : Full t os u) (ne : replies os≠[]) :
    ∃ s pre, Full t pre s ∧ replies pre=replies os ∧ EndsReply pre ∧ Silent s u := by
  induction h with
  | nil t=>exact (ne rfl).elim
  | cons st r ih =>
    rename_i t v u o os
    by_cases e:replies os=[]
    · cases o with
      | none => exact (ne e).elim
      | some n =>
        refine ⟨v,[some n],.cons st (.nil v),?_,⟨[],n,rfl⟩,r.silentOnly e⟩
        simp [replies,show os.filterMap id=[] from e]
    · obtain ⟨s,pre,hr,eq,er,hs⟩ := ih e
      obtain ⟨p,n,ep⟩ := er
      refine ⟨s,o::pre,.cons st hr,?_,⟨o::p,n,by simp [ep]⟩,hs⟩
      cases o <;> simp [replies,show pre.filterMap id=os.filterMap id from eq]

#print axioms Full.compatible
#print axioms Full.childPrefix
#print axioms Full.tagUnique
#print axioms Full.cutLastReply
end NativeLongAsk.OrderSemantic.TraversalTraceHost

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt
open NativeLongAsk.OrderSemantic.TraversalTraceHost
open NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.OrderSemantic.TraversalPath

attribute [local irreducible] sourceI rawMacro rowLabel

def rx (r : Aperture.MarkerAddress.Receipt) := unary (rowLabel (.proj 0)) (encode r.1 r.2)
def rowLabels (p : Path) := p.map rx
def labels (p : Path) := (rowLabels p).filter (·≠0)

theorem checkedSound {t : Term} {p : Path} {out : Nat}
    (h : check sourceI (code t) p=some out) :
    ∃ u os, Full t os u ∧ code u=out ∧ os.map labelCode=rowLabels p := by
  induction p generalizing t out with
  | nil => exact ⟨t,[],.nil t,Option.some.inj h,rfl⟩
  | cons r p ih =>
    unfold check at h
    split at h
    next ok =>
      obtain ⟨u,o,step,e,label⟩ := acceptedSourceSound ok
      rw [e,Nat.add_sub_cancel] at h
      obtain ⟨v,os,trace,ev,el⟩ := ih h
      exact ⟨v,o::os,.cons step trace,ev,by simp [rowLabels,rx,label,el]⟩
    next _=>contradiction

theorem checkedComplete {t u : Term} {os : List (Option Nat)} (h : Full t os u) :
    ∃ p : Path, check sourceI (code t) p=some (code u) ∧ os.map labelCode=rowLabels p := by
  induction h with
  | nil t => exact ⟨[],rfl,rfl⟩
  | cons s r ih =>
    obtain ⟨z,hz,e,el⟩ := acceptedSourceComplete s
    obtain ⟨p,hp,lp⟩ := ih
    refine ⟨z::p,?_,?_⟩
    · simp [check,hz,e,hp]
    · simp [rowLabels,rx,el,lp]

theorem labelProjection (os : List (Option Nat)) :
    (os.map labelCode).filter (·≠0)=(replies os).map (fun n=>labelCode (some n)) := by
  induction os with
  | nil=>rfl
  | cons o os ih =>
    cases o <;> simp [replies,labelCode_zero_iff] <;> simpa [replies] using ih

#print axioms checkedSound
#print axioms checkedComplete
end NativeLongAsk.OrderSemantic.TraversalPathHost

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk NativeLazyReceipt
open NativeLongAsk.OrderSemantic.TraversalTraceHost
open NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.OrderSemantic.TraversalPath

attribute [local irreducible] sourceI rawMacro rowLabel

theorem rowLabelEval {n : Nat} (r : PR n) (xs : Fin n→Nat) :
    (rowLabel r).eval xs=unary (rowLabel (.proj 0)) (r.eval xs) := by
  unfold rowLabel unary
  simp only [runOne,PR.eval,cons,Fin.cases_zero]

theorem labelStepEmpty (acc : List Nat) :
    unary labelStep (encode 0 (pack acc))=encode 0 (pack acc) := by
  unfold unary labelStep
  simp only [runChoose,runPair,runOne,runFirst,PR.eval,cons,Fin.cases_zero,decoded]
  rfl

theorem labelStepCons (r : Aperture.MarkerAddress.Receipt) (p : Path) (acc : List Nat) :
    unary labelStep (encode (rawWord (r::p)) (pack acc))=
      encode (rawWord p) (pack (if rx r=0 then acc else rx r::acc)) := by
  unfold unary labelStep
  simp only [runChoose,runPair,runOne,runFirst,runSecond,runHd,runTl,runInc,PR.eval,cons,Fin.cases_zero,decoded,
    rawWord,List.map_cons,pack,Nat.add_sub_cancel]
  -- the packed path is visibly positive, even if its row has code zero
  rw [ite_eq_right (Nat.succ_ne_zero _)]
  rw [rowLabelEval]
  simp only [runHd,runOne,runFirst,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]
  change encode (rawWord p) (if rx r=0 then pack acc else encode (rx r) (pack acc)+1)=_
  by_cases e:rx r=0
  · rw [ite_eq_left e,ite_eq_left e];rfl
  · rw [ite_eq_right e,ite_eq_right e];rfl

theorem labelLoop (p : Path) (acc : List Nat) (fuel : Nat) (h : p.length≤fuel) :
    loop (unary labelStep) fuel (encode (rawWord p) (pack acc))=
      encode 0 (pack ((labels p).reverse++acc)) := by
  induction p generalizing fuel acc with
  | nil =>
    change loop (unary labelStep) fuel (encode 0 (pack acc))=encode 0 (pack acc)
    exact frozen (labelStepEmpty acc) fuel
  | cons r p ih =>
    cases fuel with
    | zero => simp at h
    | succ n =>
      rw [loopStep,labelStepCons]
      rw [ih _ n (by simpa using h)]
      by_cases e:rx r=0 <;> simp [labels,rowLabels,e,List.reverse_cons,List.append_assoc]

theorem labelScanExact (p : Path) :
    unary labelScanPR (rawWord p)=pack ((labels p).reverse) := by
  unfold unary labelScanPR
  simp only [runOne,runSecond,runTwo,runPair,PR.eval,cons,Fin.cases_zero]
  rw [runIterate]
  change (decode (loop (unary labelStep) (rawWord p) (encode (rawWord p) (pack [])))).2=_
  rw [labelLoop p [] _ (rawLength p)]
  simp [decoded]

theorem pairModelNat (a b : Nat) : Aperture.PRA.pairN a b=encode a b := by
  have e : Aperture.PRA.at2 (pair (.proj 0) (.proj 1)) a b=Aperture.PRA.pairN a b := by
    unfold Aperture.PRA.at2
    rw [Aperture.PRA.pairE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
    rfl
  rw [←e]
  change test (pair (.proj 0) (.proj 1)) a b=_
  rw [test,runPair]
  rfl

theorem widthPack (w : List Nat) : Aperture.PRA.Rows.width (pack w)=w.length := by
  induction w with
  | nil => exact Aperture.PRA.Rows.widthNil
  | cons a w ih =>
    have e : Aperture.PRA.consN a (pack w)=pack (a::w) := by
      unfold Aperture.PRA.consN
      rw [pairModelNat]
      rfl
    rw [←e,Aperture.PRA.Rows.widthCons,ih]
    rfl

theorem widthNat (p : Path) : unary Aperture.PRA.Rows.widthCode (rawWord p)=p.length := by
  change Aperture.PRA.Rows.width (rawWord p)=p.length
  unfold rawWord
  rw [widthPack,List.length_map]

theorem rawWordSurj (n : Nat) : ∃ p : Path, rawWord p=n := by
  refine ⟨(unpack n).map decode,?_⟩
  unfold rawWord
  rw [List.map_map]
  simp [Function.comp_def,encoded,pack_unpack]


theorem lastDrop (p : Path) (hn : p≠[]) :
    p.drop (p.length-1)=[p.getLast hn] := by
  induction p with
  | nil => contradiction
  | cons r p ih =>
    cases p with
    | nil=>rfl
    | cons a p =>
      change (r::a::p).drop (p.length+1)=[(r::a::p).getLast (by simp)]
      rw [List.drop_succ_cons]
      simpa using ih (by simp)

theorem lastLabelExact (p : Path) (hn : p≠[]) :
    unary (lastLabelPR (.proj 0)) (rawWord p)=rx (p.getLast hn) := by
  unfold unary lastLabelPR
  rw [rowLabelEval,runHd,runTwo,runOne,runPred,runOne]
  change unary (rowLabel (.proj 0))
    ((decode (test (iterate tails) (unary Aperture.PRA.Rows.widthCode (rawWord p)-1) (rawWord p)-1)).1)=_
  rw [widthNat]
  unfold rawWord
  rw [dropCode,←List.map_drop,lastDrop p hn]
  simp [pack,decoded,rx]

#print axioms checkedSound
#print axioms checkedComplete
#print axioms labelScanExact
#print axioms lastLabelExact
end NativeLongAsk.OrderSemantic.TraversalPathHost
