import OpenTraversalObservations
import TraversalObservationReceipts
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeAnnotationErasure
open OrderTraversalShape TraversalTraceHost TraversalPathHost TraversalPath
open NativeLongAsk.ReceiptProofPlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch Aperture.MarkerAddress

attribute [local irreducible] sourceI canonicalChild labelScanPR

def MarkedRealizes (t : Term) (m : MarkedValue) : Prop :=
    ∃ u,Silent t u ∧ shape u=.app m.realize (S.num 0)

theorem MarkedRealizes.observe {t : Term} {m : MarkedValue} {s : Shape} (h : MarkedRealizes t m)
    (hs : ShapeTraversal s m) :
    ∃ u os,Full t os u ∧ replies os=s.tagReplies ∧ shape u=S.num s.tag := by
  obtain ⟨u,hu,eu⟩:=h
  obtain ⟨v,hv,ev⟩:=hs.observe.native u eu
  obtain ⟨a,ha,ea⟩:=Full.ofSilent hu
  obtain ⟨b,hb,eb⟩:=Full.ofReplyRun hv
  exact ⟨v,a++b,ha.append hb,by simp [replies,show a.filterMap id=[] from ea,show b.filterMap id=_ from eb],ev⟩

theorem MarkedRealizes.child {t : Term} {m : MarkedValue} {s a : Shape} {n : Nat}
    (h : MarkedRealizes t m) (hs : ShapeTraversal s m) (hc : ShapeChild s n a) :
    ∃ w,ShapeTraversal a w ∧ ∃ u os,Full t os u ∧ replies os=s.childReplies n ∧ shape u=.app w.realize (S.num 0) := by
  obtain ⟨u,hu,eu⟩:=h
  obtain ⟨w,hw,hr⟩:=hs.child hc
  obtain ⟨v,hv,ev⟩:=hr.native u eu
  obtain ⟨a,ha,ea⟩:=Full.ofSilent hu
  obtain ⟨b,hb,eb⟩:=Full.ofReplyRun hv
  exact ⟨w,hw,v,a++b,ha.append hb,by simp [replies,show a.filterMap id=[] from ea,show b.filterMap id=_ from eb],ev⟩

def Shape.childArity : Shape→Nat
  | .exp _=>1
  | _=>2

theorem childLabelsShape (s : Shape) (n : Nat) : childLabels s.childArity n=s.childReplies n := by
  cases s <;> rfl

theorem markedCanonicalChildExists {t : Term} {m : MarkedValue} {s a : Shape} {n : Nat}
    (h : MarkedRealizes t m) (hs : ShapeTraversal s m) (hc : ShapeChild s n a) :
    ∃ p,test canonicalChild p (childKey (code t) s.childArity n)=1 := by
  obtain ⟨w,hw,u,os,trace,eo,eu⟩ := h.child hs hc
  rw [←childLabelsShape] at eo
  have ne : replies os≠[] := by rw [eo]; unfold childLabels;split <;> simp
  obtain ⟨s',pre,run,eq,ends,_⟩ := trace.cutLastReply ne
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

theorem markedCanonicalChildCorrect {t : Term} {m : MarkedValue} {s a : Shape} {n p : Nat}
    (h : MarkedRealizes t m) (hs : ShapeTraversal s m) (hc : ShapeChild s n a)
    (hp : test canonicalChild p (childKey (code t) s.childArity n)=1) :
    ∃ u path w,rawWord path=p ∧ path≠[] ∧ check sourceI (code t) path=some (code u) ∧
      ShapeTraversal a w ∧ MarkedRealizes u w := by
  have hd := (childRecordExact _ _ _ _).mp ((leastAcceptExact childAccept _ _).mp (show test (leastAccept childAccept) _ _=1 from by simpa only [canonicalChild] using hp)).1
  obtain ⟨path,hpath⟩ := rawWordSurj p
  unfold childRecordData at hd
  rw [←hpath,checkStatusExact,widthNat] at hd
  cases e : check sourceI (code t) path with
  | none=>simp [e] at hd
  | some out=>
    simp only [e] at hd
    obtain ⟨_,ne,labels,last⟩ := hd
    have pn : path≠[] := by simpa using ne
    obtain ⟨u,os,trace,eu,el⟩:=checkedSound e
    have eq:=labelsFromPath el labels
    have ends:=endsReplyFromLast el pn last
    obtain ⟨w,hw,z,ps,ref,eref,ez⟩:=h.child hs hc
    rw [←childLabelsShape] at eref
    have hsilent:=trace.childPrefix ref (eq.trans eref.symm) ends
    exact ⟨u,path,w,hpath,pn,eu ▸ e,hw,⟨z,hsilent,ez⟩⟩

/-- A node stores its actual canonical history from a fixed source
root, and the shape reached by that history. Its endpoint may still
have the finite silent computation preceding the next observation. -/
structure ActualNode (root : Term) (s : Shape) where
  value : MarkedValue
  term : Term
  path : Path
  checked : check sourceI (code root) path=some (code term)
  shapeCert : ShapeTraversal s value
  realized : MarkedRealizes term value

theorem rootNode {g b : Nat} {t : Term} (h : openStageTraversal g b=some t) :
    Nonempty (ActualNode t (stageShape g b)) := by
  obtain ⟨m,hm,hr⟩:=openStageTraversalRealizes h
  exact ⟨⟨m,t,[],rfl,hm,hr⟩⟩

def ActualNode.numeric {root : Term} {s : Shape} (x : ActualNode root s) : Nat :=
  encodePath x.path

theorem properCheckedExtension {q t u : Nat} {p r : Path}
    (hp : check sourceI q p=some t) (hr : check sourceI t r=some u) (hne : r≠[]) :
    test (beforeCodePR sourceI q) (encodePath (p++r)) (encodePath p)=1 := by
  have hpr : check sourceI q (p++r)=some u := by rw [check_append,hp];exact hr
  rw [beforeCodeExact]
  have enc (p : Path) : ¬ encodePath p<2 := by simp [encodePath]
  simp only [beforeCode,validCode,pathRoundtrip,enc,decide_false,Bool.false_or,Aperture.MarkerAddress.valid,hpr,hp,
    Option.isSome_some,ite_true,ite_false]
  have hk : Aperture.KB.before (indexWord p++indexWord r) (indexWord p)=true := by
    have hn : indexWord r≠[] := by simpa [indexWord] using hne
    have aux (xs ys : List Nat) (hy : ys≠[]) : Aperture.KB.before (xs++ys) xs=true := by
      induction xs with
      | nil=>cases ys <;> simp_all [Aperture.KB.before]
      | cons a xs ih=>simp [Aperture.KB.before,ih]
    exact aux _ _ hn
  simpa [indexWord] using hk

/-- Canonical child receipt, retained with its actual strict position
in the already source-certified traversal KB order. -/
theorem ActualNode.childExists {root : Term} {s a : Shape} {n : Nat}
    (x : ActualNode root s) (h : ShapeChild s n a) :
    ∃ y : ActualNode root a,
      test (beforeCodePR sourceI (code root)) y.numeric x.numeric=1 ∧
      ∃ r, y.path=x.path++r ∧ test canonicalChild (rawWord r) (childKey (code x.term) s.childArity n)=1 := by
  obtain ⟨p,hp⟩:=markedCanonicalChildExists x.realized x.shapeCert h
  obtain ⟨u,r,w,er,ne,hr,hs,hw⟩:=markedCanonicalChildCorrect x.realized x.shapeCert h hp
  have hac : check sourceI (code root) (x.path++r)=some (code u) := by
    rw [check_append,x.checked]
    exact hr
  exact ⟨⟨w,u,x.path++r,hac,hs,hw⟩,properCheckedExtension x.checked hr ne,r,rfl,er.symm ▸ hp⟩

noncomputable def ActualNode.child {root : Term} {s a : Shape} {n : Nat}
    (x : ActualNode root s) (h : ShapeChild s n a) : ActualNode root a :=
  Classical.choose (x.childExists h)

theorem ActualNode.childStrict {root : Term} {s a : Shape} {n : Nat}
    (x : ActualNode root s) (h : ShapeChild s n a) :
    test (beforeCodePR sourceI (code root)) (x.child h).numeric x.numeric=1 :=
  (Classical.choose_spec (x.childExists h)).1

#print axioms markedCanonicalChildExists
#print axioms markedCanonicalChildCorrect
#print axioms ActualNode.childStrict
end NativeLongAsk.OrderSemantic.OpenAggregate
