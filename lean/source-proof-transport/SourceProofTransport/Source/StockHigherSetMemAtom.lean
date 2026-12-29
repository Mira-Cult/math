import SourceProofTransport.Source.StockHigherSetEqAtom
import SourceProofTransport.Source.StockHigherSetMove

/-! Exact authored Membership covariance: no amount of syntactic equal
output creates a supplied higher Good or substituted proof tree. -/
namespace StockHigherSetMemAtom
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov
open StockHigherSetFrameBasis StockHigherSetNumberFrame StockHigherSetEqAtom
open StockScopedDescMove StockHigherScopedOperand StockSealedRelationTermSelf
open StockBucketOrderedFill StockSetMovePass

def TermBound (k : Nat) (C : Br) (H : Frame) (s : SortTy) (a : Tm) : Prop :=
  ∃ d, H.term s a C = some (obj H.namesL a,obj H.namesR a,d) ∧
    Bound k s C d (obj H.namesL a) (obj H.namesR a)

theorem termBound {k c C H} (G : Good k c C H) (s : SortTy) (a : Tm) (fit : a.has c s = true) :
    TermBound k C H s a := by
  cases s with
  | nat =>
    obtain ⟨u,rfl,U⟩ := StockNatCovOfFrame.natTerm fit
    let p := recipe H C u
    obtain ⟨actual,base⟩ := elaborates G.numbers.basis u U
    have nr : p.value = num H.namesR u :=
      StockKnownNatReflTotal.numCongr u (fun i h =>
        (decodeAt G.numbers.basis (a := u) (StockKnownNumberTotal.usedInScope c u U i h)).2)
    have nl : p.value = num H.namesL u :=
      StockKnownNatReflTotal.numCongr u (fun i h =>
        (decodeAt G.numbers.basis (a := u) (StockKnownNumberTotal.usedInScope c u U i h)).1)
    have A : OK k [] p.value (.obj 0) := by
      rw [nl]
      exact G.l.num G.minimum u U
    refine ⟨.natTermSelf p,actual,?_⟩
    change StockHigherCovNatScope.Here k C 0 (.natTermSelf p) (num H.namesL u) (num H.namesR u)
    rw [← nl,← nr]
    exact .term p base A
  | set t =>
    obtain ⟨u,rfl,_,_⟩ := StockNatCovOfFrame.setTerm fit
    exact ownSetTerm G t u fit

theorem exactMem {k c C H} (G : Good k c C H) {s : SortTy} {a b : Tm} {i j}
    (typed : (Fm.mem s a b).wf c = true) (rows : Slots H (.mem s a b) C i j) :
    ∃ p rs, StockSetMatrixCov.prepare H (.mem s a b) C i j = some p ∧
      Shape k k C p rs ∧ ∀ r ∈ rs, StockHigherScopedOperand.Code k r := by
  let F := Fm.mem s a b
  let X := form H.namesL F
  let Y := form H.namesR F
  let src := obj H.namesL a
  let dst := obj H.namesR a
  let Q := obj H.namesL b
  let W := obj H.namesR b
  have yes : (atPort C i (plus H F) && atPort C j (minus H F)) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true rows.left,decide_eq_true rows.right⟩
  have oldPos : pos (.ap Q src) ∈ C := List.mem_iff_getElem?.mpr ⟨i,rows.left⟩
  have oldNeg : neg (.ap W dst) ∈ C := List.mem_iff_getElem?.mpr ⟨j,rows.right⟩
  by_cases same : X = Y
  · let p := StockCanonicalSpec.identity X C
    have negX : neg X ∈ C := by rw [same]; exact oldNeg
    have checked : p.check k C = true :=
      StockCanonicalSpec.identity_check (G.l.form G.minimum G.width typed) oldPos negX
    refine ⟨.ready p,[],?_,.ready p checked,by simp⟩
    unfold StockSetMatrixCov.prepare
    change (if !(atPort C i (plus H F) && atPort C j (minus H F)) then none else
      if X = Y then some (Sketch.ready p) else setMember H s a b C) = _
    rw [yes]
    change (if X = Y then some (Sketch.ready p) else setMember H s a b C) = _
    rw [ite_eq_left same]
  · have P := Bool.and_eq_true_iff.mp typed
    have A := (Bool.and_eq_true_iff.mp P.1).2
    have B := P.2
    have fits : s.level+1 < k := by
      have z : (SortTy.set s).level < c.length := of_decide_eq_true (Bool.and_eq_true_iff.mp P.1).1
      simpa only [G.width,SortTy.level] using z
    obtain ⟨da,ra,eA⟩ := termBound G s a A
    obtain ⟨db,rb,eB⟩ := termBound G (.set s) b B
    have pred : Scoped k (.set s) C 0 db Q W := eB
    obtain ⟨M,licensed⟩ := StockHigherSetMove.moveExact
      (show s.level < k by omega) pred (q := da) (rev := false) (Between.refl _ _) eA oldPos
    let close : Sketch := .ready (.clash W dst)
    have freshPos : pos (.ap W dst) ∈ M.roof := M.returned
    obtain ⟨P0,eq⟩ := M.extendsRoof
    have keep : neg (.ap W dst) ∈ M.roof := by rw [eq]; exact List.mem_append_right _ oldNeg
    have done : Shape k k M.roof close [] := .ready (.clash W dst)
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true freshPos,decide_eq_true keep⟩)
    obtain ⟨p,move,final⟩ := M.finishShape (next := fun _ => some close) rfl done
    refine ⟨p,M.jobs,?_,by simpa only [List.append_nil] using final,fun q h => (licensed q h).2⟩
    unfold StockSetMatrixCov.prepare
    change (if !(atPort C i (plus H F) && atPort C j (minus H F)) then none else
      if X = Y then some (Sketch.ready (StockCanonicalSpec.identity X C)) else setMember H s a b C) = _
    rw [yes]
    change (if X = Y then some (Sketch.ready (StockCanonicalSpec.identity X C)) else setMember H s a b C) = _
    rw [ite_eq_right same]
    unfold setMember
    rw [ra,rb]
    exact move

end StockHigherSetMemAtom
