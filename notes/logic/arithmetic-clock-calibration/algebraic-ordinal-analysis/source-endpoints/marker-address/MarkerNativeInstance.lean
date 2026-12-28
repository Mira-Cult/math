import MarkerNativeRelational
import MarkerNativeSyntax
import MarkerAddressPRA
namespace NativeLongAsk.FinitePlan
theorem selected_unique {t u v o} (h : Selected t o u) (h' : Selected t o v) :
    u=v := by
  have a := labeledCandidate_complete h
  rw [labeledCandidate_complete h'] at a
  cases a
  rfl

theorem silent_unique {t u v rs ss}
    (h : SilentReceiptChain t rs u) (hq : quiet u=true)
    (h' : SilentReceiptChain t ss v) (hq' : quiet v=true) : u=v := by
  induction h generalizing v ss with
  | nil =>
    cases h' with
    | nil => rfl
    | cons hb ha hk hl ht =>
      have hs := SourceReceipt.sound _ hk
      rw [hb,ha,hl] at hs
      simp [quiet,labeledCandidate_complete hs] at hq
  | cons hb ha hk hl ht ih =>
    have hs := SourceReceipt.sound _ hk
    rw [hb,ha,hl] at hs
    cases h' with
    | nil => simp [quiet,labeledCandidate_complete hs] at hq'
    | cons hb' ha' hk' hl' ht' =>
      have hs' := SourceReceipt.sound _ hk'
      rw [hb',ha',hl'] at hs'
      have e := selected_unique hs hs'
      cases e
      exact ih hq ht' hq'

theorem checkMacro_unique {t n c d u v}
    (h : checkMacro t n c=some u) (h' : checkMacro t n d=some v) : u=v := by
  obtain ⟨_,qu,su,cu⟩ := checkMacro_sound h
  obtain ⟨_,qv,sv,cv⟩ := checkMacro_sound h'
  have e := selected_unique su sv
  rw [e] at cu
  exact silent_unique cu qu cv qv

#print axioms checkMacro_unique

end NativeLongAsk.FinitePlan


namespace NativeLongAsk.FinitePlan
open NativeLazyReceipt.Semantic

theorem checkSilent_complete {t u : Term} {rs : List SourceReceipt}
    (h : SilentReceiptChain t rs u) (hq : quiet u=true) :
    checkSilent t rs=some u := by
  induction h with
  | nil => simp [checkSilent,hq]
  | cons hb ha hk hl chain ih => simp [checkSilent,hb,ha,hk,hl,ih hq]

theorem quietState (q : QuietState root) : quiet q.val.val=true := by
  unfold quiet
  simp [q.property]

def macroOfReply {root} {q : QuietState root} {n} (r : QueryReply q n) : MacroCode :=
  ⟨r.receipt,r.silentReceipts⟩

theorem queryMacroComplete {root} {q : QuietState root} {n} (r : QueryReply q n) :
    checkMacro q.val.val n (macroOfReply r)=some r.out.val.val := by
  simp [checkMacro,macroOfReply,quietState q,r.receiptSource,r.receiptOK,r.receiptLabel,
    checkSilent_complete r.chain (quietState r.out)]

theorem queryMacroSound {root} {hr : Acc NativeAsk.Step (erase root)}
    (q : QuietState root) (n : Nat) (m : MacroCode) (t : Term)
    (h : checkMacro q.val.val n m=some t) :
    ∃ r : QueryReply q n, queryReply hr q n=some r ∧ r.out.val.val=t := by
  obtain ⟨_,_,hs,_⟩ := checkMacro_sound h
  unfold queryReply
  rw [labeledCandidate_complete hs]
  let r : QueryReply q n := {
    out := (quietNormalize hr ⟨m.first.after,.step q.val.property hs⟩).out
    receipt := (receiptOfVerified q.val.val ⟨some n,⟨m.first.after,hs⟩⟩).val
    receiptOK := (receiptOfVerified q.val.val ⟨some n,⟨m.first.after,hs⟩⟩).property.1
    receiptLabel := receiptOfVerified_label _ _
    receiptSource := (receiptOfVerified q.val.val ⟨some n,⟨m.first.after,hs⟩⟩).property.2.1
    silentReceipts := (quietNormalize hr ⟨m.first.after,.step q.val.property hs⟩).silentReceipts
    silentOK := (quietNormalize hr ⟨m.first.after,.step q.val.property hs⟩).receiptsOK
    path := (quietNormalize hr ⟨m.first.after,.step q.val.property hs⟩).path.after_edge ⟨some n,hs⟩
    chain := (receiptOfVerified q.val.val ⟨some n,⟨m.first.after,hs⟩⟩).property.2.2.symm ▸
      (quietNormalize hr ⟨m.first.after,.step q.val.property hs⟩).chain }
  refine ⟨r,rfl,?_⟩
  exact checkMacro_unique (queryMacroComplete r) h

#print axioms queryMacroComplete
#print axioms queryMacroSound
end NativeLongAsk.FinitePlan


namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code NativeLazyReceipt.Semantic
open Aperture.MarkerAddress

theorem termFlagExact (n : Nat) :
    unary (syntaxFlagPR .term) n=1 ↔ ∃ t : Term,tCode t=n := by
  rw [actualSyntaxFlagExact]
  change (decTerm (treeDecode n)).isSome=true ↔ _
  cases e : decTerm (treeDecode n) with
  | none =>
    constructor
    · simp
    · rintro ⟨t,rfl⟩
      simp [tCode,tree_roundtrip] at e
  | some t =>
    constructor
    · intro _
      exact ⟨t,by rw [tCode,encTerm_of_dec e,treeDecode_inverse]⟩
    · intro _;rfl

theorem macroFlagExact (n : Nat) :
    unary (syntaxFlagPR .macro) n=1 ↔ ∃ m : MacroCode,mCode m=n := by
  rw [actualSyntaxFlagExact]
  change (decMacro (treeDecode n)).isSome=true ↔ _
  cases e : decMacro (treeDecode n) with
  | none =>
    constructor
    · simp
    · rintro ⟨m,rfl⟩
      simp [mCode,tree_roundtrip] at e
  | some m =>
    constructor
    · intro _
      exact ⟨m,by rw [mCode,encMacro_of_dec e,treeDecode_inverse]⟩
    · intro _;rfl

def markerNative : Interface :=
  nativeInterface (macroPR quietPR sourceRelPR) (syntaxFlagPR .term) (syntaxFlagPR .macro)

theorem markerNativeExact (p i c u : Nat) :
    status markerNative p i c=u+1 ↔
      ∃ q : Term, ∃ m : MacroCode, ∃ t : Term,
        tCode q=p ∧ mCode m=c ∧ tCode t=u ∧ checkMacro q (diagPair i).1 m=some t := by
  unfold markerNative
  rw [nativeStatusPositive,batch_diag,termFlagExact,macroFlagExact]
  constructor
  · rintro ⟨⟨q,hq⟩,⟨m,hm⟩,hs⟩
    rw [←hq,←hm,actualMacroExact] at hs
    cases e : checkMacro q (diagPair i).1 m with
    | none => simp [e] at hs
    | some t =>
      simp [e] at hs
      exact ⟨q,m,t,hq,hm,hs,e⟩
  · rintro ⟨q,m,t,rfl,rfl,rfl,h⟩
    refine ⟨⟨q,rfl⟩,⟨m,rfl⟩,?_⟩
    rw [actualMacroExact,h]

theorem nativeQueryMacro {root} {hr : Acc NativeAsk.Step (erase root)}
    (q : QuietState root) (i : Nat) (c u : Nat)
    (h : status markerNative (tCode q.val.val) i c=u+1) :
    ∃ r : QueryReply q (diagPair i).1, queryReply hr q (diagPair i).1=some r ∧
      tCode r.out.val.val=u := by
  obtain ⟨p,m,t,hp,hm,ht,he⟩ := (markerNativeExact _ _ _ _).mp h
  have e := (tCode_eq_iff _ _).mp hp
  subst p
  obtain ⟨r,hr',hu⟩ := queryMacroSound (hr:=hr) q _ m t he
  exact ⟨r,hr',by rw [hu,ht]⟩

theorem nativeQueryReceipt {root} {q : QuietState root} {i : Nat}
    (r : QueryReply q (diagPair i).1) :
    status markerNative (tCode q.val.val) i (mCode (macroOfReply r)) =
      tCode r.out.val.val+1 := by
  apply (markerNativeExact _ _ _ _).mpr
  exact ⟨q.val.val,macroOfReply r,r.out.val.val,rfl,rfl,rfl,queryMacroComplete r⟩

theorem leastPositive (p : Nat→Nat) (n : Nat) (h : p n≠0) :
    ∃ c, c≤n ∧ p c≠0 ∧ ∀ j<c,p j=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j<n,p j≠0
    · obtain ⟨j,hj,hj'⟩ := e
      obtain ⟨c,hc,hc',hz⟩ := ih j hj hj'
      exact ⟨c,by omega,hc',hz⟩
    · refine ⟨n,by omega,h,?_⟩
      intro j hj
      exact Classical.byContradiction (fun hz => e ⟨j,hj,hz⟩)

theorem nativeQueryLeaf {root} (hr : Acc NativeAsk.Step (erase root))
    (q : QuietState root) (i : Nat) (ha : queryActive q=true) :
    ∃ c, accepts markerNative (tCode q.val.val) (i,c)=true ∧
      status markerNative (tCode q.val.val) i c =
        tCode (queryNext hr q i).val.val+1 := by
  obtain ⟨r,hr'⟩ := queryReply_exists hr q ha (diagPair i).1
  have e := nativeQueryReceipt r
  obtain ⟨c,hc,hz,hl⟩ := leastPositive (status markerNative (tCode q.val.val) i) _ (by rw [e]; omega)
  have hc' : accepts markerNative (tCode q.val.val) (i,c)=true := by
    simp [accepts,hz,List.all_eq_true]
    exact hl
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hz
  obtain ⟨s,hs,ht⟩ := nativeQueryMacro (hr:=hr) q i c u (by simpa [Nat.succ_eq_add_one] using hu)
  have eq : s=r := by rw [hr'] at hs; exact (Option.some.inj hs).symm
  subst s
  refine ⟨c,hc',?_⟩
  rw [queryNext,queryNextN,hr']
  change status markerNative (tCode q.val.val) i c = tCode r.out.val.val+1
  rw [ht]
  simpa [Nat.succ_eq_add_one] using hu

def rootCode (root : Term) (hr : Acc NativeAsk.Step (erase root)) : Nat :=
  tCode (initialQuiet root hr).out.val.val

def rootComparator (root : Term) (hr : Acc NativeAsk.Step (erase root)) : PR 2 :=
  beforeCodePR markerNative (rootCode root hr)

theorem rootLocalPRA (root : Term) (hr : Acc NativeAsk.Step (erase root)) :
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain []
      (ObjectProof.localDescentMatrix markerNative (rootCode root hr)) :=
  ObjectProof.localDescentProof markerNative _

#print axioms markerNativeExact
#print axioms nativeQueryMacro
#print axioms nativeQueryReceipt
#print axioms nativeQueryLeaf
#print axioms rootLocalPRA
end NativeLongAsk.FinitePlan.Numeric
