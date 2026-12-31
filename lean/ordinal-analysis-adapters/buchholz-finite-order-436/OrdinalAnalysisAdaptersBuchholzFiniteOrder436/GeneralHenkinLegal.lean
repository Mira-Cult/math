import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinGenerators
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralModelLegal
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Legality
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open ClassicalBuchholz.GeneralObject.Generators
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]
local notation "cmp" => GeneralNumeric.ModelSyntax.compare

def Legal (t : Q B) := legal t=S 0
def O (i t : Q B) := dom i t=S 0
def HeadGood (i a t : Q B) := headGood i a t=S 0

theorem legalSeen {Y : Type} {a : Y→Assign.Map} {t : Y→Q B}
    (hr : Rich a) (tt : Term a t) : Form B.table a (fun y=>Legal (t y)) :=
  same (Term.one (GeneralNumeric.legalPR (TagInput.cmp (M:=Q B)) (TagInput.valid (M:=Q B))) tt) (Term.fixed hr (S 0))

theorem oSeen {Y : Type} {a : Y→Assign.Map} {i t : Y→Q B}
    (hr : Rich a) (it : Term a i) (tt : Term a t) : Form B.table a (fun y=>O (i y) (t y)) :=
  same (Term.two (GeneralNumeric.OPR (TagInput.cmp (M:=Q B))) it tt) (Term.fixed hr (S 0))

theorem checkTerm {Y : Type} {a : Y→Assign.Map} {n t i : Y→Q B}
    (nt : Term a n) (tt : Term a t) (it : Term a i) : Term a (fun y=>checkG (n y) (t y) (i y)) := by
  apply Term.application (GeneralNumeric.generatorCheck (TagInput.cmp (M:=Q B)))
  intro k
  cases k using Fin.cases with
  | zero => exact nt
  | succ k =>
    cases k using Fin.cases with
    | zero => exact tt
    | succ k =>
      cases k using Fin.cases with
      | zero => exact it
      | succ k => exact Fin.elim0 k

theorem checkExact (t i : Q B) : ∀ n : Q B,
    (checkG n t i=0 ∨ checkG n t i=S 0) ∧
    (checkG n t i=S 0 ↔ ∀ u,u < n → G i t u → Less u t) := by
  apply inductionQ
  · have h := root.next .nat
    have nt := Term.here B base
    have tt := Term.fixed h t
    have it := Term.fixed h i
    have c0 := same (checkTerm nt tt it) (Term.fixed h 0)
    have c1 := same (checkTerm nt tt it) (Term.fixed h (S 0))
    refine Form.conj (Form.disj c0 c1) ?_
    have all : Form B.table (ext .nat base) (fun q=>∀ u,u < lit B q.1 → G i t u → Less u t) := by
      apply allQ
      have ut := Term.here B (ext .nat base)
      have hr := h.next .nat
      exact Form.arr (seenLt ut nt.old) (Form.arr (gSeen hr it.old tt.old ut) (lessSeen hr ut tt.old))
    exact (Form.conj (Form.arr c1 all) (Form.arr all c1)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · rw [←zeroExact B,checkGZero,oneExact,zeroExact]
    exact ⟨Or.inr rfl,⟨fun _ u hu=>False.elim (no_lt_zero u hu),fun _=>rfl⟩⟩
  · intro n ih
    have hall : (∀ u,u < S n → G i t u → Less u t) ↔
        (∀ u,u < n → G i t u → Less u t) ∧ (G i t n → Less n t) := by
      constructor
      · intro h
        exact ⟨fun u hu=>h u (lt_s (lt_le hu)),h n (le_refl _)⟩
      · rintro ⟨h,g⟩ u hu huG
        rcases Numerics.trichotomy u n with l|e|r
        · exact h u l huG
        · exact e ▸ g (e ▸ huG)
        · exact False.elim (Numerics.not_lt (le_of_lt_s hu) r)
    rw [←succExact B,checkGStep,zeroExact,oneExact]
    rcases ih.1 with h|h
    · rw [h,ite_eq_left rfl]
      refine ⟨Or.inl rfl,?_⟩
      constructor
      · intro e; exact False.elim (S_ne_zero _ e.symm)
      · intro hh
        have e := ih.2.mpr ((hall.mp (by rw [succExact] at hh; exact hh)).1)
        exact False.elim (S_ne_zero _ (e.symm.trans h))
    · rw [h,ite_eq_right (S_ne_zero _)]
      rcases gBit t i n with g|g
      · rw [g,ite_eq_left rfl]
        refine ⟨Or.inr rfl,?_⟩
        rw [succExact,hall]
        constructor
        · intro _
          exact ⟨ih.2.mp h,fun k=>False.elim (S_ne_zero _ (k.symm.trans g))⟩
        · intro _; rfl
      · rw [g,ite_eq_right (S_ne_zero _)]
        have bits : cmp n t=0 ∨ cmp n t=S 0 := by
          rcases triAll n t with ⟨_,e,_⟩|⟨e,_⟩|⟨e,_⟩
          · exact Or.inl e
          · exact Or.inr e
          · exact Or.inl e
        refine ⟨bits,?_⟩
        rw [succExact,hall]
        exact ⟨fun e=>⟨ih.2.mp h,fun _=>e⟩,fun e=>e.2 g⟩

theorem oExact (i t : Q B) : O i t ↔ ∀ u,G i t u → Less u t := by
  unfold O
  rw [domCheck,succExact]
  constructor
  · intro h u hu
    exact (checkExact t i (S t)).2.mp h u (lt_s (lt_le (gBound t i u hu))) hu
  · intro h
    exact (checkExact t i (S t)).2.mpr (fun u _=>h u)

theorem oBit (i t : Q B) : dom i t=0 ∨ dom i t=S 0 := by
  rw [domCheck,succExact]
  exact (checkExact t i (S t)).1

theorem headBit (i a t : Q B) : headGood i a t=0 ∨ headGood i a t=S 0 := by
  rcases rawCases t with e|⟨j,b,u,e⟩
  · rw [e,headGoodZero,oneExact]; exact Or.inr rfl
  · subst t
    rw [headGoodNode,oneExact,zeroExact]
    split
    · exact Or.inr rfl
    · split
      · split
        · exact Or.inr rfl
        · rcases triAll b a with ⟨_,h,_⟩|⟨h,_⟩|⟨h,_⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl h
      · exact Or.inl rfl

theorem legalBit : ∀ t : Q B, legal t=0 ∨ legal t=S 0 := by
  apply strongInduction (P:=fun t=>legal t=0 ∨ legal t=S 0)
  · have t := Term.here B base
    have h := root.next .nat
    exact Form.disj (same (Term.one (GeneralNumeric.legalPR (TagInput.cmp (M:=Q B)) (TagInput.valid (M:=Q B))) t) (Term.fixed h 0)) (legalSeen h t)
  · intro t ih
    rcases rawCases t with e|⟨i,a,s,e⟩
    · rw [e,legalZero,oneExact]; exact Or.inr rfl
    · subst t
      rw [legalNode,zeroExact]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact headBit i a s

theorem legalZeroTrue : Legal (0 : Q B) := by
  unfold Legal
  rw [←zeroExact B,legalZero,oneExact,zeroExact]

theorem legalNodeIff (i a t : Q B) :
    Legal (node i a t) ↔ Legal a ∧ Legal t ∧ O i a ∧ HeadGood i a t ∧ tagAdmitted i := by
  unfold Legal O HeadGood
  rw [legalNode,zeroExact]
  by_cases hi : tagAdmitted i <;> rcases legalBit a with ha|ha <;> rcases legalBit t with ht|ht <;> rcases oBit i a with ho|ho <;>
    simp [hi,ha,ht,ho,S_ne_zero,Ne.symm (S_ne_zero (0 : Q B))]

theorem fLegal : ∀ t i u : Q B, Legal t → F i t u → Legal u ∧ O i u := by
  apply strongInduction (P:=fun t=>∀ i u,Legal t → F i t u → Legal u ∧ O i u)
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (legalSeen hr t) (Form.arr (fSeen hr i t u) (Form.conj (legalSeen hr u) (oSeen hr i u)))
  · intro t ih i u ht hu
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at hu; exact False.elim (noFZero _ _ hu)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      obtain ⟨la,ls,oa,_⟩ := (legalNodeIff _ _ _).mp ht
      rcases (fNode _ _ _ _ _).mp hu with hu|⟨e,huEq⟩|⟨_,hu⟩
      · exact ih s hs i u ls hu
      · subst j; subst u; exact ⟨la,oa⟩
      · exact ih a ha i u la hu

#print axioms oExact
#print axioms legalNodeIff
#print axioms fLegal
end
end ClassicalBuchholz.GeneralObject.Legality
