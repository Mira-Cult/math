import SourceProofTransport.Source.StockHigherSetEqAtom
import SourceProofTransport.Source.StockHigherScopedOperand

/-! Actual finite syntax preparation at the first logical heads. Any
lower hole carries signed descriptor data, not a supplied solved Tree. -/
namespace StockHigherSetPropCases
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov
open StockHigherSetFrameBasis StockHigherSetEqAtom StockBucketOrderedFill
open StockSealedRelationTermSelf (Sketch atPort)

def Out (k : Nat) (H : Frame) (a : Fm) (C : Br) (i j : Nat) : Prop :=
  ∃ p rs, prepare H a C i j = some p ∧ Shape k k C p rs ∧
    ∀ r ∈ rs, StockHigherScopedOperand.Code k r

def Hyp (k : Nat) (a : Fm) : Prop :=
  ∀ {c C H i j}, Good k c C H → a.wf c = true → Slots H a C i j → Out k H a C i j

theorem hits {C H a i j} (h : Slots H a C i j) :
    (atPort C i (plus H a) && atPort C j (minus H a)) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.left,decide_eq_true h.right⟩

theorem exposedPositive {C H a i j} (h : Slots H a C i j) : plus H a ∈ C :=
  List.mem_iff_getElem?.mpr ⟨i,h.left⟩
theorem exposedNegative {C H a i j} (h : Slots H a C i j) : minus H a ∈ C :=
  List.mem_iff_getElem?.mpr ⟨j,h.right⟩

theorem exactBot {k : Nat} : Hyp k .bot := by
  intro c C H i j G _ input
  let p : Tree := .bot
  have audit : p.check k C = true := decide_eq_true (exposedPositive input)
  refine ⟨.ready p,[],?_,.ready p audit,by simp⟩
  unfold prepare
  change (if !(atPort C i (plus H .bot) && atPort C j (minus H .bot)) then none else some (Sketch.ready p)) = _
  rw [hits input]
  rfl

theorem exactNeg {k : Nat} {a : Fm} (ih : Hyp k a) : Hyp k (.neg a) := by
  intro c C H i j G wf input
  let L := form H.namesL a
  let R := form H.namesR a
  let D := pos R::neg L::C
  have good : Good k c D H.rev := G.rev.prefix [pos R,neg L]
  obtain ⟨p,rs,run,tree,joined⟩ := ih good wf (show Slots H.rev a D 0 1 from ⟨rfl,rfl⟩)
  have rootP : pos (.neg L) ∈ C := exposedPositive input
  have rootN : neg (.neg R) ∈ neg L::C := List.Mem.tail _ (exposedNegative input)
  refine ⟨.notT L (.notF R p),rs,?_,.notT L rootP (.notF R rootN tree),joined⟩
  unfold prepare
  change (if !(atPort C i (plus H (.neg a)) && atPort C j (minus H (.neg a))) then none else
    (prepare H.rev a D 0 1).bind _) = _
  rw [hits input]
  change (prepare H.rev a D 0 1).bind _ = _
  rw [run]
  rfl

theorem exactAnd {k : Nat} {a b : Fm} (ih : Hyp k a) (jh : Hyp k b) : Hyp k (.and a b) := by
  intro c C H i j G wf input
  let L := form H.namesL a
  let R := form H.namesL b
  let X := form H.namesR a
  let Y := form H.namesR b
  let D := pos L::pos R::C
  let E1 := neg X::D
  let E2 := neg Y::D
  have wf' := Bool.and_eq_true_iff.mp wf
  obtain ⟨p,rs,run,tree,lo⟩ := ih (G.prefix [neg X,pos L,pos R]) wf'.1 (show Slots H a E1 1 0 from ⟨rfl,rfl⟩)
  obtain ⟨q,ss,step,task,up⟩ := jh (G.prefix [neg Y,pos L,pos R]) wf'.2 (show Slots H b E2 2 0 from ⟨rfl,rfl⟩)
  have rootP : pos (.conj L R) ∈ C := exposedPositive input
  have rootN : neg (.conj X Y) ∈ D := List.Mem.tail _ (List.Mem.tail _ (exposedNegative input))
  refine ⟨.andT L R (.andF X Y p q),rs++ss,?_,.andT L R rootP (.andF X Y rootN tree task),?_⟩
  · unfold prepare
    change (if !(atPort C i (plus H (.and a b)) && atPort C j (minus H (.and a b))) then none else
      (prepare H a E1 1 0).bind _) = _
    rw [hits input]
    change (prepare H a E1 1 0).bind _ = _
    change prepare H a E1 1 0 = some p at run
    rw [run]
    change (prepare H b E2 2 0).bind _ = _
    change prepare H b E2 2 0 = some q at step
    rw [step]
    rfl
  · intro r h
    exact (List.mem_append.mp h).elim (lo r) (up r)

theorem exactImp {k : Nat} {a b : Fm} (ih : Hyp k a) (jh : Hyp k b) : Hyp k (.imp a b) := by
  intro c C H i j G wf input
  let L := form H.namesL a
  let R := form H.namesL b
  let X := form H.namesR a
  let Y := form H.namesR b
  let AL := E.conj L (.neg R)
  let AR := E.conj X (.neg Y)
  let D := pos AR :: neg AL :: C
  let F := pos X :: pos (.neg Y) :: D
  let E1 := neg L :: F
  let E2 := neg Y :: pos R :: neg (.neg R) :: F
  let pre := [pos X,pos (.neg Y),pos AR,neg AL]
  have wf' := Bool.and_eq_true_iff.mp wf
  obtain ⟨p,rs,run,tree,lo⟩ := ih (G.rev.prefix (neg L::pre)) wf'.1
    (show Slots H.rev a E1 1 0 from ⟨rfl,rfl⟩)
  obtain ⟨q,ss,step,task,up⟩ := jh (G.prefix ([neg Y,pos R,neg (.neg R)]++pre)) wf'.2
    (show Slots H b E2 1 0 from ⟨rfl,rfl⟩)
  have rootP : pos (.neg AL) ∈ C := exposedPositive input
  have rootN : neg (.neg AR) ∈ neg AL::C := List.Mem.tail _ (exposedNegative input)
  have oldAL : neg AL ∈ F := .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  have rightY : pos (.neg Y) ∈ pos R :: neg (.neg R) :: F :=
    .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  refine ⟨.notT AL (.notF AR (.andT X (.neg Y)
    (.andF L (.neg R) p (.notF R (.notT Y q))))),rs++ss,?_,?_,?_⟩
  · unfold prepare
    change (if !(atPort C i (plus H (.imp a b)) && atPort C j (minus H (.imp a b))) then none else
      (prepare H.rev a E1 1 0).bind _) = _
    rw [hits input]
    change (prepare H.rev a E1 1 0).bind _ = _
    change prepare H.rev a E1 1 0 = some p at run
    rw [run]
    change (prepare H b E2 1 0).bind _ = _
    change prepare H b E2 1 0 = some q at step
    rw [step]
    rfl
  · exact .notT AL rootP (.notF AR rootN (.andT X (.neg Y) (List.Mem.head _)
      (.andF L (.neg R) oldAL tree (.notF R (List.Mem.head _) (.notT Y rightY task)))))
  · intro r h
    exact (List.mem_append.mp h).elim (lo r) (up r)

theorem exactOr {k : Nat} {a b : Fm} (ih : Hyp k a) (jh : Hyp k b) : Hyp k (.or a b) := by
  intro c C H i j G wf input
  let L := form H.namesL a
  let R := form H.namesL b
  let X := form H.namesR a
  let Y := form H.namesR b
  let AL := E.conj (.neg L) (.neg R)
  let AR := E.conj (.neg X) (.neg Y)
  let D := pos AR :: neg AL :: C
  let F := pos (.neg X) :: pos (.neg Y) :: D
  let E1 := neg X :: pos L :: neg (.neg L) :: F
  let E2 := neg Y :: pos R :: neg (.neg R) :: F
  let pre := [pos (.neg X),pos (.neg Y),pos AR,neg AL]
  have wf' := Bool.and_eq_true_iff.mp wf
  obtain ⟨p,rs,run,tree,lo⟩ := ih (G.prefix ([neg X,pos L,neg (.neg L)]++pre)) wf'.1
    (show Slots H a E1 1 0 from ⟨rfl,rfl⟩)
  obtain ⟨q,ss,step,task,up⟩ := jh (G.prefix ([neg Y,pos R,neg (.neg R)]++pre)) wf'.2
    (show Slots H b E2 1 0 from ⟨rfl,rfl⟩)
  have rootP : pos (.neg AL) ∈ C := exposedPositive input
  have rootN : neg (.neg AR) ∈ neg AL::C := List.Mem.tail _ (exposedNegative input)
  have oldAL : neg AL ∈ F := .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  have rightX : pos (.neg X) ∈ pos L :: neg (.neg L) :: F := .tail _ (.tail _ (List.Mem.head _))
  have rightY : pos (.neg Y) ∈ pos R :: neg (.neg R) :: F :=
    .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  refine ⟨.notT AL (.notF AR (.andT (.neg X) (.neg Y)
    (.andF (.neg L) (.neg R) (.notF L (.notT X p)) (.notF R (.notT Y q))))),rs++ss,?_,?_,?_⟩
  · unfold prepare
    change (if !(atPort C i (plus H (.or a b)) && atPort C j (minus H (.or a b))) then none else
      (prepare H a E1 1 0).bind _) = _
    rw [hits input]
    change (prepare H a E1 1 0).bind _ = _
    change prepare H a E1 1 0 = some p at run
    rw [run]
    change (prepare H b E2 1 0).bind _ = _
    change prepare H b E2 1 0 = some q at step
    rw [step]
    rfl
  · exact .notT AL rootP (.notF AR rootN (.andT (.neg X) (.neg Y) (List.Mem.head _)
      (.andF (.neg L) (.neg R) oldAL (.notF L (List.Mem.head _) (.notT X rightX tree))
        (.notF R (List.Mem.head _) (.notT Y rightY task)))))
  · intro r h
    exact (List.mem_append.mp h).elim (lo r) (up r)

end StockHigherSetPropCases
