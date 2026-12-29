import GradedClocks.MarkerAddress
import GradedClocks.Internal.ApertureWideLiteral

/-! A receipt-free intrinsic chart for the actual graph-clock move tree.
The old visible-only address cannot count private steps. Here each admitted
physical graph edge is one source choice, repeated fairly. No normalized
quiet graphMacro is produced and no paid-history comparator is imported. -/
namespace Aperture.MarkerAddress.Graph
open Bridge Code Batch

/-- Append a digit to an ordinary (unpaired) packed chronological word. -/
def snocPR : PR 2 :=
  let p : PR 2 := .proj 0
  let a : PR 2 := .proj 1
  two reverseOntoPR (two reverseOntoPR p .zero) (inc (pair a .zero))

theorem snocExact (p : KB.Word) (a : Nat) :
    test snocPR (KB.pack p) a = KB.pack (p ++ [a]) := by
  unfold test snocPR
  simp only [runTwo,runInc,runPair]
  change test reverseOntoPR (test reverseOntoPR (KB.pack p) (KB.pack [])) (KB.pack [a]) = _
  rw [reverseOntoExact,List.append_nil,reverseOntoExact,List.reverse_reverse]

/-- The quiet endpoint is a packed path in the actual universal graph.
Receipt zero is the only possible receipt, and the status is the successor
of the new path exactly when the new graph position is legal. -/
def graphMacro : PR 3 :=
  let child := two snocPR (.proj 0) (.proj 1)
  chooseZero (.proj 2)
    (chooseZero (one Graded.Wide.literalValid (sub child (constantPR 1))) .zero (inc child)) .zero

def interface : Interface := ⟨graphMacro, second⟩

def repeatIndex (i : Nat) : Nat := encode i i

theorem scheduled (i : Nat) : unary interface.schedule (repeatIndex i) = i := by
  simp [interface,repeatIndex,runSecond,decoded]

theorem statusExactGraph (p : KB.Word) (i c : Nat) :
    status interface (KB.pack p) i c =
      if c = 0 ∧ KB.valid (Graded.capOmega true) (p ++ [(decode i).2]) = true
      then KB.pack (p ++ [(decode i).2]) + 1 else 0 := by
  unfold status interface graphMacro
  simp only [runChoose,runOne,runTwo,runSub,constantExact,runInc]
  change (if c = 0 then if unary Graded.Wide.literalValid
    (test snocPR (KB.pack p) (unary second i) - 1) = 0 then 0 else
    test snocPR (KB.pack p) (unary second i) + 1 else 0) = _
  rw [runSecond,snocExact,Graded.Wide.literalValidEq]
  have h : KB.pack (p ++ [(decode i).2]) ≠ 0 := by
    cases p <;> simp [KB.pack]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ KB.pack (p ++ [(decode i).2])),KB.unpack_pack]
  by_cases hc : c = 0 <;> cases hv : KB.valid (Graded.capOmega true) (p ++ [(decode i).2]) <;> simp [hc]

theorem receiptZero (p : KB.Word) (i : Nat)
    (h : KB.valid (Graded.capOmega true) (p ++ [i]) = true) :
    accepts interface (KB.pack p) (repeatIndex i,0) = true := by
  simp [accepts,statusExactGraph,repeatIndex,decoded,h]

/-- In the original visible-only chart all accepted paths sharing the
same index word are identical. Hence no change in silent machine state
can be charged by a strict move in that order without changing address. -/
theorem noSilentDescent (M : Interface) (q : Nat) (p s : Path)
    (hp : valid M q p = true) (hs : valid M q s = true)
    (h : indexWord p = indexWord s) :
    test (beforeCodePR M q) (encodePath p) (encodePath s) = 0 := by
  have e := canonicalPath M q p s hp hs h
  subst s
  rw [beforeCodeExact,beforeCode_irrefl]
  rfl

/-- If the source move is legal, its receipt is known immediately (zero).
The intrinsic marker order steps down and the endpoint is the actual graph
word; a quiet graphMacro producer is unnecessary. -/
theorem directStep (p : Path) (w : KB.Word) (i : Nat)
    (hp : check interface 0 p = some (KB.pack w))
    (h : KB.valid (Graded.capOmega true) (w ++ [i]) = true) :
    check interface 0 (p ++ [(repeatIndex i,0)]) = some (KB.pack (w ++ [i])) ∧
    test (beforeCodePR interface 0) (test appendOnePR (encodePath p) (encode (repeatIndex i) 0)) (encodePath p) = 1 := by
  have hr := receiptZero w i h
  obtain ⟨hs,_⟩ := step interface 0 (KB.pack w) p (repeatIndex i,0) hp hr
  rw [statusExactGraph] at hs
  simp [repeatIndex,decoded,h] at hs
  exact ⟨hs,literalAppendStep interface 0 (KB.pack w) p (repeatIndex i,0) hp hr⟩


/-- Map an actual chronological graph word to fair-index zero-receipt path. -/
def liftWord (w : KB.Word) : Path := w.map fun i => (repeatIndex i,0)

def digitPR : PR 1 := pair (pair (.proj 0) (.proj 0)) .zero

def liftWordPR : PR 2 := add (two (mapCode digitPR) (.proj 0) (.proj 1)) (constantPR 2)

theorem liftWordExact (w : KB.Word) :
    test liftWordPR w.length (KB.pack w) = encodePath (liftWord w) := by
  unfold test liftWordPR
  simp only [runAdd,runTwo,constantExact]
  change test (mapCode digitPR) w.length (KB.pack w) + 2 = _
  rw [runMap]
  have e : unary digitPR = fun i => encode (repeatIndex i) 0 := by
    funext i
    unfold digitPR unary repeatIndex
    simp only [runPair,PR.eval,cons,Fin.cases_zero]
  rw [e]
  simp [liftWord,encodePath,List.map_map,Function.comp_def]

theorem validPrefix (T : Tree Nat) (u v : KB.Word)
    (h : KB.valid T (u++v) = true) : KB.valid T u = true := by
  induction u generalizing T with
  | nil => cases T <;> rfl
  | cons a u ih =>
    cases T with
    | leaf => simp [KB.valid] at h
    | node f => exact ih (f a) h

theorem liftedCheck (w : KB.Word)
    (h : KB.valid (Graded.capOmega true) w = true) :
    check interface 0 (liftWord w) = some (KB.pack w) := by
  suffices aux : ∀ r : KB.Word, KB.valid (Graded.capOmega true) r.reverse = true →
      check interface 0 (liftWord r.reverse) = some (KB.pack r.reverse) by
    simpa using aux w.reverse (by simpa using h)
  intro r
  induction r with
  | nil => intro _; rfl
  | cons i r ih =>
    simp only [List.reverse_cons]
    intro hv
    have hw := validPrefix _ r.reverse [i] hv
    simpa [liftWord,List.map_append] using (directStep (liftWord r.reverse) r.reverse i (ih hw) hv).1

/-- Direct PR transport of any legal graph edge into the new chart.
Unlike transfer through the paid-history comparator, the conclusion is
literal comparison of fair intrinsic class addresses. -/
theorem liftedLiteralStep (w : KB.Word) (i : Nat)
    (h : KB.valid (Graded.capOmega true) (w++[i]) = true) :
    test (beforeCodePR interface 0)
      (test liftWordPR (w.length+1) (KB.pack (w++[i])))
      (test liftWordPR w.length (KB.pack w)) = 1 := by
  rw [show w.length+1 = (w++[i]).length by simp,liftWordExact,liftWordExact]
  have hp := liftedCheck w (validPrefix _ w [i] h)
  have e : liftWord (w++[i]) = liftWord w ++ [(repeatIndex i,0)] := by simp [liftWord]
  rw [e,← appendOneExact]
  exact (directStep (liftWord w) w i hp h).2


/-- Complete child schedule, not just selected witness indices. -/
theorem acceptsExactGraph (p : KB.Word) (i c : Nat) :
    accepts interface (KB.pack p) (i,c) = true ↔
      c = 0 ∧ KB.valid (Graded.capOmega true) (p ++ [(decode i).2]) = true := by
  by_cases hc : c = 0
  · subst c
    simp [accepts,statusExactGraph]
  · simp [accepts,statusExactGraph,hc]

def graphWord (p : Path) : KB.Word := p.map (fun r => (decode r.1).2)
def zeroReceipts (p : Path) : Bool := p.all (fun r => r.2 == 0)

/-- Every accepted address is an actual fair graph path and conversely.
This establishes the entire source, not merely the selected trace. -/
theorem checkExactGraph (p : Path) : check interface 0 p =
    if zeroReceipts p && KB.valid (Graded.capOmega true) (graphWord p)
    then some (KB.pack (graphWord p)) else none := by
  suffices aux : ∀ r : Path, check interface 0 r.reverse =
      if zeroReceipts r.reverse && KB.valid (Graded.capOmega true) (graphWord r.reverse)
      then some (KB.pack (graphWord r.reverse)) else none by
    simpa using aux p.reverse
  intro r
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [List.reverse_cons,check_append,ih]
    have ew : graphWord (r.reverse++[a]) = graphWord r.reverse ++ [(decode a.1).2] := by simp [graphWord]
    have ez : zeroReceipts (r.reverse++[a]) = (zeroReceipts r.reverse && a.2 == 0) := by simp [zeroReceipts,List.all_append]
    rw [ew,ez]
    cases hz : zeroReceipts r.reverse <;> cases hv : KB.valid (Graded.capOmega true) (graphWord r.reverse) <;> simp
    · have hf : KB.valid (Graded.capOmega true) (graphWord r.reverse ++ [(decode a.1).2]) = false := by
        cases e : KB.valid (Graded.capOmega true) (graphWord r.reverse ++ [(decode a.1).2])
        · rfl
        · have hh := validPrefix _ _ _ e
          simp [hv] at hh
      simp [hf]
    · rcases a with ⟨i,c⟩
      simp only [check]
      by_cases hc : c = 0 <;> cases he : KB.valid (Graded.capOmega true) (graphWord r.reverse ++ [(decode i).2]) <;>
        simp [acceptsExactGraph,statusExactGraph,hc,he]


/-- Code 2 is exactly the greatest universal-root class. Removing it
cannot delete any proper source-path class, including original marks. -/
theorem topGreatest (a : Nat) (h : a ≠ 2) : beforeCode interface 0 a 2 = true := by
  have e : decodePath 2 = [] := pathRoundtrip []
  have hv : validCode interface 0 2 = true := by simp [validCode,e,valid,check]
  cases ha : validCode interface 0 a
  · simp [beforeCode,ha,hv]
  · by_cases hs : a < 2
    · simp [beforeCode,ha,hv,hs]
    · have ne : decodePath a ≠ [] := by
        intro q
        have hh := numberRoundtrip a (by omega)
        rw [q] at hh
        exact h hh.symm
      cases q : decodePath a with
      | nil => contradiction
      | cons r w => simp [beforeCode,ha,hv,hs,e,q,indexWord,KB.before]

#print axioms topGreatest
#print axioms checkExactGraph
#print axioms liftedLiteralStep
#print axioms noSilentDescent
#print axioms directStep
end Aperture.MarkerAddress.Graph
