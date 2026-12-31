import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostParamMarks
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinSetRecursion
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open ClassicalBuchholz.FullObject.Compare (strongInduction)
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

def legalFrom (M : Membership B) (c p : Q B) :=
  M.supports CanonMark p ∧ decoratedFollowM c p≠Z

theorem legalFromSeen (M : Membership B) : BinaryVisible B (legalFrom M) :=
  fun h tc tp=>Form.conj (M.supportsSeen canonMarkVisible h tp)
    (same (decoratedFollowSeen tc tp) (Term.fixed h Z)).neg

theorem legalCons (M : Membership B) (c a p : Q B) (h : legalFrom M c (push a p)) :
    CanonMark a ∧ c≠Z ∧ legalFrom M (nextM (Aperture.PRA.P c) (eraseIndexM a) (fieldM 2 a)) p := by
  have hs:=(M.supportsCons a p).mp h.1
  have hf:=h.2
  rw [decoratedFollowPush] at hf
  have hc:c≠Z := by
    intro z
    rw [ite_eq_left z,decoratedFollowZero] at hf
    exact hf rfl
  rw [ite_eq_right hc] at hf
  exact ⟨hs.1,hc,hs.2,hf⟩

theorem canonKeyEq (a b : Q B) (ha : CanonMark a) (hb : CanonMark b)
    (f : fieldM 0 a=fieldM 0 b) (g : fieldM 1 a=fieldM 1 b)
    (r : fieldM 1 (fieldM 2 a)=fieldM 1 (fieldM 2 b))
    (s : fieldM 2 (fieldM 2 a)=fieldM 2 (fieldM 2 b)) : a=b := by
  have e : fieldM 2 a=fieldM 2 b := by
    calc
      _ = nodeM 0 [fieldM 1 (fieldM 2 a),fieldM 2 (fieldM 2 a)] := ha.1
      _ = nodeM 0 [fieldM 1 (fieldM 2 b),fieldM 2 (fieldM 2 b)] := by rw [r,s]
      _ = _ := hb.1.symm
  rcases ha.2 with ha|ha <;> rcases hb.2 with hb|hb
  · exact ha.trans (by rw [g,e,←hb])
  · have h:=congrArg (fieldM 0) ha
    have k:=congrArg (fieldM 0) hb
    rw [fieldNodeListM] at h k
    have z: Aperture.PRA.lit 0 = (Aperture.PRA.lit 1 : Q B) := h.symm.trans (f.trans k)
    exact False.elim ((show (0:Nat)≠1 by decide) ((litEqIff _ _).mp z))
  · have h:=congrArg (fieldM 0) ha
    have k:=congrArg (fieldM 0) hb
    rw [fieldNodeListM] at h k
    have z: Aperture.PRA.lit 1 = (Aperture.PRA.lit 0 : Q B) := h.symm.trans (f.trans k)
    exact False.elim ((show (1:Nat)≠0 by decide) ((litEqIff _ _).mp z))
  · exact ha.trans (by rw [g,e,←hb])

theorem equalHead (M : Membership B) (c a b p q : Q B)
    (ha : legalFrom M c (push a p)) (hb : legalFrom M c (push b q))
    (f : fieldM 0 a=fieldM 0 b) (g : fieldM 1 a=fieldM 1 b) : a=b := by
  obtain ⟨sa,_,hp⟩:=legalCons M c a p ha
  obtain ⟨sb,_,hq⟩:=legalCons M c b q hb
  have ei : eraseIndexM a=eraseIndexM b := by unfold eraseIndexM;rw [f,g]
  have nzp : nextM (Aperture.PRA.P c) (eraseIndexM a) (fieldM 2 a)≠Z := by
    intro z
    have e:=hp.2
    rw [z,decoratedFollowZero] at e
    exact e rfl
  have nzq : nextM (Aperture.PRA.P c) (eraseIndexM b) (fieldM 2 b)≠Z := by
    intro z
    have e:=hq.2
    rw [z,decoratedFollowZero] at e
    exact e rfl
  have ep:=(Aperture.PRA.pos nzp).symm
  have eq:=(Aperture.PRA.pos nzq).symm
  rw [ei] at ep
  have h:=nextUniqueM ep eq
  exact canonKeyEq a b sa sb f g h.2.1 h.2.2

theorem costLexTotal (M : Membership B) {H : Nat}
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) (C : Lex true (markBefore (B:=B) H)) :
    ∀ p q c,legalFrom M c p→legalFrom M c q→C.lt p q∨p=q∨C.lt q p := by
  apply strongInduction (P:=fun p=>∀ q c,legalFrom M c p→legalFrom M c q→C.lt p q∨p=q∨C.lt q p)
  · apply allQ;apply allQ
    let p:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let q:=(Term.here B (ext .nat base)).old (s:=.nat)
    let c:=Term.here B (ext .nat (ext .nat base))
    let h:=((root.next .nat).next .nat).next .nat
    exact Form.arr (legalFromSeen M h c p) (Form.arr (legalFromSeen M h c q)
      (Form.disj (C.visible h p q) (Form.disj (same p q) (C.visible h q p))))
  · intro p ih q c hp hq
    rcases word p with rfl|⟨a,p,rfl⟩
    · rcases word q with rfl|⟨b,q,rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ((C.zeroRight _).mpr ⟨rfl,push_ne _ _⟩))
    · rcases word q with rfl|⟨b,q,rfl⟩
      · exact .inl ((C.zeroRight _).mpr ⟨rfl,push_ne _ _⟩)
      · rcases markTri lin a b with h|⟨f,g⟩|h
        · exact .inl ((C.cons _ _ _ _).mpr (.inl h))
        · have e:=equalHead M c a b p q hp hq f g
          subst b
          have left:=(legalCons M c a p hp).2.2
          have right:=(legalCons M c a q hq).2.2
          rcases ih p (tail_lt _ _) q _ left right with h|e|h
          · exact .inl ((C.cons _ _ _ _).mpr (.inr ⟨rfl,h⟩))
          · exact .inr (.inl (e ▸ rfl))
          · exact .inr (.inr ((C.cons _ _ _ _).mpr (.inr ⟨rfl,h⟩)))
        · exact .inr (.inr ((C.cons _ _ _ _).mpr (.inl h)))

end
end FiniteOrderAnalysis.HenkinCostAccessibility
