import FiniteOrderAnalysis.HenkinNuCollapse
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinVisiblePadding
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
noncomputable section
variable {B : Base}

def padded (P : Q B→Prop) (r : Q B→Q B→Prop) (a b : Q B) :=
  (P a∧P b∧r a b)∨(¬P a∧(P b∨(¬P b∧a<b)))

theorem visible {P : Q B→Prop} {r : Q B→Q B→Prop} (p : UnaryVisible B P) (q : BinaryVisible B r) :
    BinaryVisible B (padded P r) := fun h a b=>Form.disj
      (Form.conj (p h a) (Form.conj (p h b) (q h a b)))
      (Form.conj (p h a).neg (Form.disj (p h b) (Form.conj (p h b).neg (seenLt a b))))

theorem agrees {P : Q B→Prop} {r : Q B→Q B→Prop} {a b : Q B} (ha : P a) (hb : P b) :
    padded P r a b↔r a b := by simp [padded,ha,hb]

theorem trans {P : Q B→Prop} {r : Q B→Q B→Prop} (tr : ∀ a b c,r a b → r b c → r a c) :
    ∀ a b c,padded P r a b→padded P r b c→padded P r a c := by
  intro a b c h g
  rcases h with ⟨pa,pb,ab⟩|⟨na,pb|⟨nb,ab⟩⟩ <;>
    rcases g with ⟨pb',pc,bc⟩|⟨nb',pc|⟨nc,bc⟩⟩
  · exact .inl ⟨pa,pc,tr _ _ _ ab bc⟩
  · exact (nb' pb).elim
  · exact (nb' pb).elim
  · exact .inr ⟨na,.inl pc⟩
  · exact (nb' pb).elim
  · exact (nb' pb).elim
  · exact (nb pb').elim
  · exact .inr ⟨na,.inl pc⟩
  · exact .inr ⟨na,.inr ⟨nc,Numerics.lt_trans ab bc⟩⟩

theorem irrefl {P : Q B→Prop} {r : Q B→Q B→Prop} (irr : ∀ a,¬ r a a) (a : Q B) :
    ¬padded P r a a := by
  rintro (⟨_,_,h⟩|⟨na,pa|⟨_,h⟩⟩)
  · exact irr a h
  · exact na pa
  · exact Numerics.not_lt (Numerics.le_refl _) h

theorem total {P : Q B→Prop} {r : Q B→Q B→Prop} (tr : ∀ a b,r a b ∨ a=b∨r b a) (a b : Q B) :
    padded P r a b ∨ a=b∨padded P r b a := by
  by_cases pa:P a <;> by_cases pb:P b
  · simpa [padded,pa,pb] using tr a b
  · exact .inr (.inr (.inr ⟨pb,.inl pa⟩))
  · exact .inl (.inr ⟨pa,.inl pb⟩)
  · simpa [padded,pa,pb] using Numerics.trichotomy a b

theorem wellFounded {P : Q B→Prop} {r : Q B→Q B→Prop}
    (p : UnaryVisible B P) (wf : NoBad B (Restrict P r)) :
    NoBad B (padded P r) := by
  rintro ⟨A,⟨x,hx⟩,step⟩
  by_cases invalid : ∃ y,Mem B A y∧¬P y
  · let R (y : Q B) := Mem B A y∧¬P y
    have vis : UnaryVisible B R := fun h t=>Form.conj (memVisible A h t) (p h t).neg
    obtain ⟨a,ha,min⟩:=minimal (natNoBad B) vis invalid
    obtain ⟨b,hb,lt⟩:=step a ha.1
    rcases lt with ⟨_,h,_⟩|⟨nb,h|⟨_,h⟩⟩
    · exact ha.2 h
    · exact ha.2 h
    · exact min b ⟨hb,nb⟩ h
  · apply wf
    refine ⟨A,⟨x,hx⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩:=step x hx
    have px : P x := Classical.byContradiction fun h=>invalid ⟨x,hx,h⟩
    have py : P y := Classical.byContradiction fun h=>invalid ⟨y,hy,h⟩
    exact ⟨y,hy,py,px,(agrees py px).mp hyx⟩

#print axioms wellFounded
end
end FiniteOrderAnalysis.HenkinVisiblePadding

