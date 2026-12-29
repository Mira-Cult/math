import SourceProofTransport.Source.StockHigherSetFrameBasis
import SourceProofTransport.Source.StockNatCovOfFrame

/-! Exact guarded covariance for the Equality atom, arbitrary authored
Nat terms and any moving higher set coordinate. -/
namespace StockHigherSetEqAtom
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov StockFiniteFormulaType
open StockHigherSetFrameBasis StockHigherSetNumberFrame
open StockSealedRelationTermSelf StockScopedDescMove StockScopedDescChildren StockBucketOrderedFill

def plus (H : Frame) (a : Fm) := pos (form H.namesL a)
def minus (H : Frame) (a : Fm) := neg (form H.namesR a)

structure Slots (H : Frame) (a : Fm) (C : Br) (i j : Nat) : Prop where
  left : C[i]? = some (plus H a)
  right : C[j]? = some (minus H a)

theorem eqIdentity {k c C H} (G : Good k c C H) {s : SortTy} {a b : Tm} {i j}
    (typed : (Fm.eq s a b).wf c = true) (rows : Slots H (.eq s a b) C i j)
    (equal : form H.namesL (.eq s a b) = form H.namesR (.eq s a b)) :
    ∃ p, prepare H (.eq s a b) C i j = some p ∧ Shape k k C p [] := by
  let A := form H.namesL (.eq s a b)
  let P := StockCanonicalSpec.identity A C
  have q : P.check k C = true := StockCanonicalSpec.identity_check (G.l.form G.minimum G.width typed)
    (List.mem_iff_getElem?.mpr ⟨i,rows.left⟩)
    (by change neg (form H.namesL (Fm.eq s a b)) ∈ C; rw [equal]; exact List.mem_iff_getElem?.mpr ⟨j,rows.right⟩)
  have yes := Bool.and_eq_true_iff.mpr ⟨decide_eq_true rows.left,decide_eq_true rows.right⟩
  refine ⟨.ready P,?_,.ready P q⟩
  unfold StockSetMatrixCov.prepare
  change (if !(atPort C i (plus H (.eq s a b)) && atPort C j (minus H (.eq s a b))) then none
    else if A = form H.namesR (.eq s a b) then some (Sketch.ready P) else _) = _
  rw [show (atPort C i (plus H (.eq s a b)) && atPort C j (minus H (.eq s a b))) = true from yes]
  change (if A = form H.namesR (.eq s a b) then some (Sketch.ready P) else _) = _
  rw [ite_eq_left equal]

theorem setStationaryNat {k c C H} (G : Good k c C H) {a b : Tm}
    (tt : (Fm.eq .nat a b).wf c = true) : form H.namesL (.eq .nat a b) = form H.namesR (.eq .nat a b) := by
  have W := Bool.and_eq_true_iff.mp tt
  obtain ⟨x,rfl,tx⟩ := StockNatCovOfFrame.natTerm (Bool.and_eq_true_iff.mp W.1).2
  obtain ⟨y,rfl,ty⟩ := StockNatCovOfFrame.natTerm W.2
  have stat (a : NumTm) (h : a.wf c = true) : num H.namesL a = num H.namesR a := by
    exact StockKnownNatReflTotal.numCongr a (fun i hi =>
      let hits := decodeAt G.numbers.basis (a := a) (StockKnownNumberTotal.usedInScope c a h i hi)
      hits.1.symm.trans hits.2)
  change E.equality .nat (num H.namesL x) (num H.namesL y) = E.equality .nat (num H.namesR x) (num H.namesR y)
  rw [stat x tx,stat y ty]

theorem exactEq {k c C H} (G : Good k c C H) {s : SortTy} {a b : Tm} {i j}
    (typed : (Fm.eq s a b).wf c = true) (rows : Slots H (.eq s a b) C i j) :
    ∃ p rs, prepare H (.eq s a b) C i j = some p ∧ Shape k k C p rs ∧ ∀ r ∈ rs, Code k r := by
  cases s with
  | nat =>
    obtain ⟨p,e,s⟩ := eqIdentity G typed rows (setStationaryNat G typed)
    exact ⟨p,[],e,s,by simp⟩
  | set t =>
    let F := Fm.eq (.set t) a b
    by_cases identity : form H.namesL F = form H.namesR F
    · obtain ⟨p,e,s⟩ := eqIdentity G typed rows identity
      exact ⟨p,[],e,s,by simp⟩
    · have W := Bool.and_eq_true_iff.mp typed
      have aFit := (Bool.and_eq_true_iff.mp W.1).2
      have bFit := W.2
      have level : t.level+1 < k := by
        have T : (.set t : SortTy).level < c.length := of_decide_eq_true (Bool.and_eq_true_iff.mp W.1).1
        simpa only [G.width,SortTy.level] using T
      obtain ⟨u,Au,_,_⟩ := StockNatCovOfFrame.setTerm aFit
      obtain ⟨v,Bv,_,_⟩ := StockNatCovOfFrame.setTerm bFit
      subst a b
      obtain ⟨d,dl,scopeD⟩ := ownSetTerm G t u aFit
      obtain ⟨e,er,scopeE⟩ := ownSetTerm G t v bFit
      let x := H.namesL (.set t) u
      let y := H.namesL (.set t) v
      let u' := H.namesR (.set t) u
      let v' := H.namesR (.set t) v
      have tyX := (StockScopedDescMove.typed scopeD).1
      have tyY := (StockScopedDescMove.typed scopeE).1
      have source : C[i]? = some (pos (.equality (.set t) x y)) := rows.left
      have target : C[j]? = some (neg (.equality (.set t) u' v')) := rows.right
      let request : Request :=
        ⟨.set t,.relation,.trans (.sym d) (.trans (.read x y i) e),C,j⟩
      have dscope : Scoped k (.set t) C 0 request.d u' v' :=
        .trans (.sym scopeD) (.trans (.read tyX tyY (by simpa only [Nat.zero_add] using source)) scopeE)
      have code : Code k request := ⟨u',v',.equality (.set t) u' v',dscope,rfl,target⟩
      refine ⟨.hole request,[request],?_,.hole request level,?_⟩
      · have yes : (atPort C i (plus H F) && atPort C j (minus H F)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true rows.left,decide_eq_true rows.right⟩
        unfold StockSetMatrixCov.prepare
        change (if !(atPort C i (plus H F) && atPort C j (minus H F)) then none else
          if form H.namesL F = form H.namesR F then _ else setEquality H (.set t) (.setVar t u) (.setVar t v) C i j) = _
        rw [yes]
        change (if form H.namesL F = form H.namesR F then _ else setEquality H (.set t) (.setVar t u) (.setVar t v) C i j) = _
        rw [ite_eq_right identity]
        unfold setEquality
        rw [dl,er]
        change (if !(atPort C i (pos (.equality (.set t) x y)) && atPort C j (neg (.equality (.set t) u' v'))) then none else _) = _
        rw [show (atPort C i (pos (.equality (.set t) x y)) && atPort C j (neg (.equality (.set t) u' v'))) = true from
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true source,decide_eq_true target⟩]
        rfl
      · intro r ro
        have q : r = request := List.mem_singleton.mp ro
        exact q.symm ▸ code

end StockHigherSetEqAtom
