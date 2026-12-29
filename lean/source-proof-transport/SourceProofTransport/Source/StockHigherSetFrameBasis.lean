import SourceProofTransport.Source.StockHigherSetNumberFrame
import SourceProofTransport.Source.StockHigherCovNatScope
import SourceProofTransport.Source.StockScopedDescChildren
import SourceProofTransport.Source.StockNatCovFrame

/-! No-clamp positional frame and exact signed set term selection. -/
namespace StockHigherSetFrameBasis
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSetMatrixCov StockHigherSetNumberFrame StockScopedDescMove
open StockFiniteFormulaType StockSealedRelationTermSelf

structure NatRows (k : Nat) (c : Ctx) (C : Br) (H : Frame) : Prop where
  basis : NatFrame k c C H
  distances : ∀ i p, i < c.depth .nat → H.numbers[i]? = some p →
    0 < p.tailDistance ∧ p.tailDistance ≤ C.length

theorem NatRows.prefix {k c C H} (W : NatRows k c C H) (P : Br) :
    NatRows k c (P++C) H := by
  refine ⟨⟨?_⟩,?_⟩
  · intro i I
    obtain ⟨p,at',l,r,e,ty⟩ := W.basis.width i I
    have b := (W.distances i p I at').2
    exact ⟨p,at',l,r,(StockNatCovNumFrame.indexCarry P C b).trans e,ty⟩
  · intro i p I at'
    obtain ⟨l,r⟩ := W.distances i p I at'
    exact ⟨l,by simp only [List.length_append]; omega⟩

theorem NatRows.rev {k c C H} (W : NatRows k c C H) : NatRows k c C H.rev := by
  refine ⟨⟨?_⟩,W.distances⟩
  intro i I
  obtain ⟨p,at',l,r,e,ty⟩ := W.basis.width i I
  exact ⟨p,at',r,l,e,ty⟩

structure View (k : Nat) (C : Br) (H : Frame) (p : SetView) : Prop where
  nonNat : p.sort ≠ .nat
  sized : p.baseWidth ≤ C.length
  l : p.left = H.namesL p.sort p.index
  r : p.right = H.namesR p.sort p.index
  code : Scoped k p.sort C 0 (p.d.raise (C.length-p.baseWidth)) p.left p.right

structure Good (k : Nat) (c : Ctx) (C : Br) (H : Frame) : Prop where
  minimum : 1 < k
  width : c.length = k
  l : Fits k [] c H.namesL
  r : Fits k [] c H.namesR
  closedL : ∀ s i, ClosedAt 0 (H.namesL s i)
  closedR : ∀ s i, ClosedAt 0 (H.namesR s i)
  numbers : NatRows k c C H
  rows : ∀ p ∈ H.views, View k C H p
  found : ∀ t i, c.allows (.set t) = true → i < c.depth (.set t) →
    ∃ p ∈ H.views, p.sort = .set t ∧ p.index = i

theorem View.prefix {k C H p} (s : View k C H p) (P : Br) :
    View k (P++C) H p := by
  have wide : p.baseWidth ≤ (P++C).length := by simp only [List.length_append]; have z := s.sized; omega
  have split : (P++C).length-p.baseWidth = P.length+(C.length-p.baseWidth) := by
    simp only [List.length_append]; have z := s.sized; omega
  have proof := StockScopedDescChildren.raiseScopes s.code P
  have r (d : Desc) (u v : Nat) : (d.raise u).raise v = d.raise (v+u) := by
    induction d <;> simp [*,Desc.raise,Nat.add_assoc]
    case natTermSelf body => rw [StockHigherCovNatScope.raiseJoin,Nat.add_comm u v]
  refine ⟨s.nonNat,wide,s.l,s.r,?_⟩
  rw [split,← r]
  exact proof

theorem View.rev {k C H p} (s : View k C H p) :
    View k C H.rev {p with left := p.right,right := p.left,d := .sym p.d} :=
  ⟨s.nonNat,s.sized,s.r,s.l,.sym s.code⟩

theorem Good.prefix {k c C H} (G : Good k c C H) (P : Br) : Good k c (P++C) H :=
  ⟨G.minimum,G.width,G.l,G.r,G.closedL,G.closedR,G.numbers.prefix P,
    fun _ at' => (G.rows _ at').prefix P,G.found⟩

theorem Good.rev {k c C H} (G : Good k c C H) : Good k c C H.rev := by
  refine ⟨G.minimum,G.width,G.r,G.l,G.closedR,G.closedL,G.numbers.rev,?_,?_⟩
  · intro p m
    obtain ⟨q,M,e⟩ := List.mem_map.mp m
    subst p
    exact (G.rows _ M).rev
  · intro t i fit I
    obtain ⟨q,M,S,idx⟩ := G.found t i fit I
    exact ⟨_,List.mem_map.mpr ⟨q,M,rfl⟩,S,idx⟩

theorem ownSetTerm {k c C H} (G : Good k c C H) (t : SortTy) (i : Nat)
    (h : (Tm.setVar t i).has c (.set t) = true) :
    ∃ d, H.term (.set t) (.setVar t i) C = some (H.namesL (.set t) i,H.namesR (.set t) i,d) ∧
      Scoped k (.set t) C 0 d (H.namesL (.set t) i) (H.namesR (.set t) i) := by
  have W : c.allows (.set t) = true ∧ i < c.depth (.set t) := by
    have b := (Bool.and_eq_true_iff.mp h).1
    exact ⟨(Bool.and_eq_true_iff.mp b).1,of_decide_eq_true (Bool.and_eq_true_iff.mp b).2⟩
  obtain ⟨q,m,S,I⟩ := G.found t i W.1 W.2
  let pred : SetView → Bool := fun p => decide (p.sort = SortTy.set t ∧ p.index = i)
  have predYes : pred q = true := decide_eq_true ⟨S,I⟩
  have live : (H.views.find? pred).isSome := List.find?_isSome.mpr ⟨q,m,predYes⟩
  let p := (H.views.find? pred).get live
  have hit : H.views.find? pred = some p := Option.eq_some_of_isSome live
  have match' : p.sort = .set t ∧ p.index = i := of_decide_eq_true (List.find?_some (p := pred) hit)
  have typed := G.rows p (List.mem_of_find?_eq_some hit)
  have L : p.left = H.namesL (.set t) i := by rw [typed.l,match'.1,match'.2]
  have R : p.right = H.namesR (.set t) i := by rw [typed.r,match'.1,match'.2]
  let d := p.d.raise (C.length-p.baseWidth)
  have clear : ¬ (p.left ≠ H.namesL (.set t) i ∨ p.right ≠ H.namesR (.set t) i ∨ C.length < p.baseWidth) := by
    simp [L,R,Nat.not_lt_of_ge typed.sized]
  refine ⟨d,?_,?_⟩
  · unfold Frame.term
    change (if t ≠ t then none else (H.views.find? pred).bind _) = _
    rw [ite_eq_right (show ¬ t ≠ t by simp),hit]
    change (if p.left ≠ H.namesL (.set t) i ∨ p.right ≠ H.namesR (.set t) i ∨ C.length < p.baseWidth
      then none else some (p.left,p.right,d)) = _
    rw [ite_eq_right clear]
    exact congrArg some (Prod.ext L (Prod.ext R rfl))
  · have code := typed.code
    rwa [match'.1,L,R] at code

end StockHigherSetFrameBasis
