import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostWordParity
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostDecoratedFollow
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinDecoratedTrie
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinReachability FiniteOrderAnalysis.HenkinRootAccessibility
open ClassicalBuchholz.FullObject.Words (packedPush)
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

def DecorValid (M : Membership B) (A : Q B→Prop) (c p : Q B) :=
  M.supports A p ∧ decoratedFollowM (Aperture.PRA.S c) p≠Z

def Digit (c p d : Q B) := d=Aperture.PRA.P (decoratedFollowM (Aperture.PRA.S c) p)

theorem decorValidSeen (M : Membership B) {A : Q B→Prop} (av : UnaryVisible B A)
    (c : Q B) : UnaryVisible B (DecorValid M A c) := by
  intro Y a p hr tp
  exact Form.conj (M.supportsSeen av hr tp)
    (same (decoratedFollowSeen (Term.fixed hr (Aperture.PRA.S c)) tp) (Term.fixed hr Z)).neg

theorem digitSeen (c : Q B) : BinaryVisible B (Digit c) := by
  intro Y a p d hr tp td
  exact same td (Term.one Aperture.Code.pred (decoratedFollowSeen (Term.fixed hr (Aperture.PRA.S c)) tp))

theorem decoratedFollowCat (c p q : Q B) :
    decoratedFollowM c (cat p q)=decoratedFollowM (decoratedFollowM c p) q := by
  rw [←catParity,decoratedFollowAppendM]

theorem decoratedFollowPush (c a p : Q B) :
    decoratedFollowM c (push a p)=decoratedFollowM (if c=Z then Z else nextM (Aperture.PRA.P c) (eraseIndexM a) (fieldM 2 a)) p := by
  rw [←packedPush,decoratedFollowConsM]

theorem digitChild (M : Membership B) (A : Q B→Prop) (c p a t d e : Q B)
    (hd : Digit c p d) (he : Digit c (cat p (push a 0)) e)
    (hv : DecorValid M A c (cat p (push a t))) : coneStep Child c e d := by
  let f := decoratedFollowM (Aperture.PRA.S c) p
  have hnon := hv.2
  rw [decoratedFollowCat,decoratedFollowPush] at hnon
  change decoratedFollowM (if f=Z then Z else nextM (Aperture.PRA.P f) (eraseIndexM a) (fieldM 2 a)) t≠Z at hnon
  have hf : f≠Z := by
    intro h
    rw [ite_eq_left h,decoratedFollowZero] at hnon
    exact hnon rfl
  rw [ite_eq_right hf] at hnon
  let g := nextM (Aperture.PRA.P f) (eraseIndexM a) (fieldM 2 a)
  have hg : g≠Z := by
    intro h
    change decoratedFollowM g t≠Z at hnon
    rw [h,decoratedFollowZero] at hnon
    exact hnon rfl
  have hprefix : decoratedFollowM (Aperture.PRA.S c) p=Aperture.PRA.S d := by
    rw [hd];exact (Aperture.PRA.pos hf).symm
  have hnext : decoratedFollowM (Aperture.PRA.S c) (cat p (push a 0))=g := by
    rw [decoratedFollowCat,decoratedFollowPush,ite_eq_right hf,←zeroExact B,decoratedFollowNilM]
  have hchild : g=Aperture.PRA.S e := by
    rw [he,hnext];exact (Aperture.PRA.pos hg).symm
  exact ⟨decoratedFollowReach hprefix,decoratedFollowReach (hnext.trans hchild),⟨eraseIndexM a,fieldM 2 a,by
    rw [hd]
    exact hchild⟩⟩

theorem headAlphabet (M : Membership B) (A : Q B→Prop) (c p a t : Q B)
    (h : DecorValid M A c (cat p (push a t))) : A a := by
  apply h.1 a
  exact (M.concat p (push a t) a).mpr (.inr ((M.cons a t a).mpr (.inl rfl)))

/-- Actual source-model upper bound on every decorated receipt path
at an internally accessible root, for any source-visible
well-founded alphabet of tags. -/
theorem decoratedTrieWF (M : Membership B) {r : Q B→Q B→Prop}
    {P : Q B→Prop} (pv : UnaryVisible B P)
    (L : Lex true r) (wf : NoBad B (Restrict P r))
    (c : Q B) (hc : CostGood c) :
    NoBad B (Restrict (DecorValid M P c) L.lt) := by
  let F : Frame B := {
    valid := DecorValid M P c
    validVisible := decorValidSeen M pv c
    wordBefore := L.lt
    wordVisible := L.visible
    emptyTop := fun x h=>Bool.noConfusion ((L.zeroLeft x).mp h).1
    alphabet := P
    alphabetBefore := r
    alphabetWF := wf
    digit := Digit c
    digitVisible := digitSeen c
    digitTotal := fun p=>⟨_,rfl⟩
    digitBefore := coneStep Child c
    digitWF := hc
    childBelow := fun p a t d e hd he hv=>digitChild M P c p a t d e hd he hv
    headValid := fun p a t h=>headAlphabet M P c p a t h
    consCompare := fun a b y x h=>(L.cons a b y x).mp h }
  exact F.wellFounded

#print axioms digitChild
#print axioms decoratedTrieWF
end
end FiniteOrderAnalysis.HenkinCostAccessibility
