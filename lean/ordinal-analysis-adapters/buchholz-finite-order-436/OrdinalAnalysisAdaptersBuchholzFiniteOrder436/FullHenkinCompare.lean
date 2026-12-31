import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullModelCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinPRAModel
import FiniteOrderAnalysis.HenkinOrderClosure
set_option autoImplicit false
open scoped Classical
namespace ClassicalBuchholz.FullObject.Compare
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}

theorem packedLE (x y : Q B) : x≤ₚy ↔ x≤y := by
  change Aperture.PRA.at2 Aperture.Code.minus y x=Aperture.PRA.Z ↔ x≤y
  rw [zeroExact]
  exact sub_is_zero

theorem packedLT (x y : Q B) : x<ₚy ↔ x<y := by
  change Aperture.PRA.S x≤ₚy ↔ Numerics.S x≤y
  rw [succExact,packedLE]

theorem strongInduction {P : Q B→Prop} (v : Predicate B P)
    (h : ∀ i, (∀ j, j < i →P j)→P i) : ∀ i,P i := by
  intro i
  apply Classical.byContradiction
  intro no
  obtain ⟨j,hj,hm⟩ := leastQ (P:=fun x=>¬P x) v.neg ⟨i,no⟩
  exact hj (h j (fun k hk=>Classical.byContradiction (hm k hk)))

def Tri (a b : Q B) :=
  (a=b ∧ FullNumeric.ModelSyntax.compare a b=0 ∧ FullNumeric.ModelSyntax.compare b a=0) ∨
  (FullNumeric.ModelSyntax.compare a b=Numerics.S 0 ∧ FullNumeric.ModelSyntax.compare b a=0) ∨
  (FullNumeric.ModelSyntax.compare a b=0 ∧ FullNumeric.ModelSyntax.compare b a=Numerics.S 0)

theorem triSeen {Y : Type} {a : Y→Assign.Map} {x y : Y→Q B}
    (hr : Rich a) (xt : Term a x) (yt : Term a y) :
    Form B.table a (fun z=>Tri (x z) (y z)) := by
  have ab := Term.two FullNumeric.comparePR xt yt
  have ba := Term.two FullNumeric.comparePR yt xt
  have ab0 := same ab (Term.fixed hr 0)
  have ba0 := same ba (Term.fixed hr 0)
  have ab1 := same ab (Term.fixed hr (Numerics.S 0))
  have ba1 := same ba (Term.fixed hr (Numerics.S 0))
  exact Form.disj (Form.conj (same xt yt) (Form.conj ab0 ba0))
    (Form.disj (Form.conj ab1 ba0) (Form.conj ab0 ba1))

theorem tagTri (i j : Q B) :
    (i=j ∧ ¬tagBefore i j ∧ ¬tagBefore j i) ∨
      (tagBefore i j ∧ ¬tagBefore j i) ∨
      (¬tagBefore i j ∧ tagBefore j i) := by
  have eq (i j : Q B) : tagBefore i j ↔ i≠0 ∧ (j=0 ∨ i < j) := by
    unfold tagBefore
    rw [zeroExact,packedLT]
  rw [eq,eq]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; simp
    · exact Or.inr (Or.inr ⟨by simp,⟨hj,Or.inl rfl⟩⟩)
  · by_cases hj : j=0
    · subst j
      exact Or.inr (Or.inl ⟨⟨hi,Or.inl rfl⟩,by simp⟩)
    · simp only [hi,hj,false_or,ne_eq,not_false_eq_true,true_and]
      rcases Numerics.trichotomy i j with hl|h|hg
      · exact Or.inr (Or.inl ⟨hl,Numerics.not_lt (Numerics.lt_le hl)⟩)
      · subst j
        exact Or.inl ⟨rfl,Numerics.not_lt (Numerics.le_refl _),Numerics.not_lt (Numerics.le_refl _)⟩
      · exact Or.inr (Or.inr ⟨Numerics.not_lt (Numerics.lt_le hg),hg⟩)

theorem triAll : ∀ a b : Q B, Tri a b := by
  apply strongInduction (P:=fun a=>∀ b,Tri a b)
  · apply allQ
    exact triSeen ((root.next .nat).next .nat) (Term.here B base).old (Term.here B _)
  · intro a ih b
    have nz : (Aperture.PRA.O : Q B)=Numerics.S 0 := by
      unfold Aperture.PRA.O
      rw [succExact,zeroExact]
    have z : (Aperture.PRA.Z : Q B)=0 := zeroExact B
    rcases rawCases a with ha|⟨i,c,t,ha⟩
    · subst a
      rcases rawCases b with hb|⟨j,d,u,hb⟩
      · subst b
        exact Or.inl ⟨rfl,by rw [compareZeroRight,z],by rw [compareZeroRight,z]⟩
      · subst b
        have hb := nodeNonzero j d u
        right; left
        rw [compareZeroLeft,compareZeroRight,ite_eq_right hb,z,nz]
        exact ⟨rfl,rfl⟩
    · subst a
      rcases rawCases b with hb|⟨j,d,u,hb⟩
      · subst b
        have ha := nodeNonzero i c t
        right; right
        rw [compareZeroRight,compareZeroLeft,ite_eq_right ha,z,nz]
        exact ⟨rfl,rfl⟩
      · subst b
        rcases tagTri i j with ⟨e,hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩
        · subst j
          by_cases e' : c=d
          · subst d
            have hrec := ih t ((packedLT _ _).mp (nodeTail i c t)) u
            rw [Tri,compareNode,compareNode,ite_eq_right hi,ite_eq_right hj,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
            rcases hrec with ⟨e,ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
            · subst u; exact Or.inl ⟨rfl,ha,hb⟩
            · exact Or.inr (Or.inl ⟨ha,hb⟩)
            · exact Or.inr (Or.inr ⟨ha,hb⟩)
          · have hrec := ih c ((packedLT _ _).mp (nodeArg i c t)) d
            rw [Tri,compareNode,compareNode,ite_eq_right hi,ite_eq_right hj,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right e',ite_eq_right (Ne.symm e')]
            rcases hrec with ⟨e,_,_⟩|⟨ha,hb⟩|⟨ha,hb⟩
            · exact False.elim (e' e)
            · exact Or.inr (Or.inl ⟨ha,hb⟩)
            · exact Or.inr (Or.inr ⟨ha,hb⟩)
        · have he : j≠i := by intro e; subst j; exact hj hi
          right; left
          rw [compareNode,compareNode,ite_eq_left hi,ite_eq_right hj,ite_eq_right he,z,nz]
          exact ⟨rfl,rfl⟩
        · have he : i≠j := by intro e; subst j; exact hi hj
          right; right
          rw [compareNode,compareNode,ite_eq_right hi,ite_eq_left hj,ite_eq_right he,z,nz]
          exact ⟨rfl,rfl⟩

#print axioms triAll
end
end ClassicalBuchholz.FullObject.Compare

namespace ClassicalBuchholz.FullObject.Compare
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullNumeric.ModelSyntax
noncomputable section
variable {B : Base}
local notation "cmp" => FullNumeric.ModelSyntax.compare
def Less (a b : Q B) := cmp a b=Numerics.S 0

theorem lessIrrefl (a : Q B) : ¬Less a a := by
  intro h
  rcases triAll a a with ⟨_,ha,_⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact S_ne_zero _ (h.symm.trans ha)
  · exact S_ne_zero _ (ha.symm.trans hb)
  · exact S_ne_zero _ (hb.symm.trans ha)

theorem tagTrans {i j k : Q B} (h : tagBefore i j) (g : tagBefore j k) : tagBefore i k := by
  have eq (x y : Q B) : tagBefore x y ↔ x≠0 ∧ (y=0 ∨ x < y) := by
    unfold tagBefore
    rw [zeroExact,packedLT]
  obtain ⟨hi,hij⟩ := (eq _ _).mp h
  obtain ⟨hj,hjk⟩ := (eq _ _).mp g
  refine (eq _ _).mpr ⟨hi,?_⟩
  rcases hjk with hk|hjk
  · exact Or.inl hk
  · rcases hij with e|hij
    · exact False.elim (hj e)
    · exact Or.inr (Numerics.lt_trans hij hjk)

theorem lessNode (i j a b t u : Q B) :
    Less (node i a t) (node j b u) ↔
      tagBefore i j ∨ (i=j ∧ (a=b ∧ Less t u ∨ a≠b ∧ Less a b)) := by
  have nz : (Aperture.PRA.O : Q B)=Numerics.S 0 := by
    unfold Aperture.PRA.O
    rw [succExact,zeroExact]
  unfold Less
  rw [compareNode,nz,zeroExact]
  by_cases hij : tagBefore i j
  · simp [hij]
  · by_cases e : i=j
    · subst j
      by_cases h : a=b <;> simp [hij,h]
    · simp [hij,e,Ne.symm (S_ne_zero (0 : Q B))]

theorem lessZeroRight (a : Q B) : ¬Less a 0 := by
  intro h
  unfold Less at h
  rw [←zeroExact B,compareZeroRight,zeroExact] at h
  exact S_ne_zero _ h.symm

theorem lessZeroLeft {a : Q B} (h : a≠0) : Less 0 a := by
  unfold Less
  rw [←zeroExact B,compareZeroLeft,ite_eq_right (by rwa [zeroExact])]
  rw [Aperture.PRA.O,succExact]
  
theorem lessSeen {Y : Type} {a : Y→Assign.Map} {x y : Y→Q B}
    (hr : Rich a) (xt : Term a x) (yt : Term a y) :
    Form B.table a (fun z=>Less (x z) (y z)) :=
  same (Term.two FullNumeric.comparePR xt yt) (Term.fixed hr (S 0))

theorem lessTrans : ∀ a b c : Q B, Less a b→Less b c→Less a c := by
  apply strongInduction (P:=fun a=>∀ b c, Less a b→Less b c→Less a c)
  · apply allQ
    apply allQ
    have a := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have b := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have c := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (lessSeen hr a b) (Form.arr (lessSeen hr b c) (lessSeen hr a c))
  · intro a ih b c hab hbc
    have z : (Aperture.PRA.Z : Q B)=0 := zeroExact B
    rcases rawCases a with ha|⟨i,x,t,ha⟩
    · rw [ha,z]
      apply lessZeroLeft
      intro hc
      subst c
      exact lessZeroRight b hbc
    · subst a
      rcases rawCases b with hb|⟨j,y,u,hb⟩
      · rw [hb,z] at hab
        exact False.elim (lessZeroRight _ hab)
      · subst b
        rcases rawCases c with hc|⟨k,w,v,hc⟩
        · rw [hc,z] at hbc
          exact False.elim (lessZeroRight _ hbc)
        · subst c
          apply (lessNode _ _ _ _ _ _).mpr
          rcases (lessNode _ _ _ _ _ _).mp hab with h|⟨e,h⟩ <;>
            rcases (lessNode _ _ _ _ _ _).mp hbc with g|⟨e',g⟩
          · exact Or.inl (tagTrans h g)
          · subst k; exact Or.inl h
          · subst j; exact Or.inl g
          · subst j; subst k
            right
            refine ⟨rfl,?_⟩
            rcases h with ⟨e,h⟩|⟨ne,h⟩ <;> rcases g with ⟨e',g⟩|⟨ne',g⟩
            · subst y; subst w
              exact Or.inl ⟨rfl,ih t ((packedLT _ _).mp (nodeTail i x t)) u v h g⟩
            · subst y; exact Or.inr ⟨ne',g⟩
            · subst w; exact Or.inr ⟨ne,h⟩
            · have hg := ih x ((packedLT _ _).mp (nodeArg i x t)) y w h g
              exact Or.inr ⟨fun e=>lessIrrefl _ (e ▸ hg),hg⟩

#print axioms lessTrans
end
end ClassicalBuchholz.FullObject.Compare
