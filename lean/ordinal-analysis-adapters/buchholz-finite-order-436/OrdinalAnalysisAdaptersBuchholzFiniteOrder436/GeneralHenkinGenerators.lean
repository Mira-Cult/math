import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralParamModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinCompare
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Generators
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]

def G (i t u : Q B) := gMem i t u=S 0
def F (i t u : Q B) := fMem i t u=S 0

theorem gTerm {Y : Type} {a : Y→Assign.Map} {i t u : Y→Q B}
    (it : Term a i) (xt : Term a t) (ut : Term a u) : Term a (fun y=>gMem (i y) (t y) (u y)) := by
  apply Term.application (GeneralNumeric.generatorPR (TagInput.cmp (M:=Q B)))
  intro k
  cases k using Fin.cases with
  | zero => exact xt
  | succ k =>
    cases k using Fin.cases with
    | zero => exact it
    | succ k =>
      cases k using Fin.cases with
      | zero => exact ut
      | succ k=>exact Fin.elim0 k

theorem fTerm {Y : Type} {a : Y→Assign.Map} {i t u : Y→Q B}
    (it : Term a i) (xt : Term a t) (ut : Term a u) : Term a (fun y=>fMem (i y) (t y) (u y)) := by
  apply Term.application (GeneralNumeric.firstGeneratorPR (TagInput.cmp (M:=Q B)))
  intro k
  cases k using Fin.cases with
  | zero => exact xt
  | succ k =>
    cases k using Fin.cases with
    | zero => exact it
    | succ k =>
      cases k using Fin.cases with
      | zero => exact ut
      | succ k=>exact Fin.elim0 k

theorem gSeen {Y : Type} {a : Y→Assign.Map} {i t u : Y→Q B}
    (hr : Rich a) (it : Term a i) (xt : Term a t) (ut : Term a u) :
    Form B.table a (fun y=>G (i y) (t y) (u y)) :=
  same (gTerm it xt ut) (Term.fixed hr (S 0))

theorem fSeen {Y : Type} {a : Y→Assign.Map} {i t u : Y→Q B}
    (hr : Rich a) (it : Term a i) (xt : Term a t) (ut : Term a u) :
    Form B.table a (fun y=>F (i y) (t y) (u y)) :=
  same (fTerm it xt ut) (Term.fixed hr (S 0))

theorem oneExact (B : Base) : (Aperture.PRA.O : Q B)=S 0 := by
  unfold Aperture.PRA.O; rw [succExact,zeroExact]

theorem gBit : ∀ t i u : Q B, gMem i t u=0 ∨ gMem i t u=S 0 := by
  apply strongInduction (P:=fun t=>∀ i u, gMem i t u=0 ∨ gMem i t u=S 0)
  · apply allQ
    apply allQ
    have t := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have i := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.disj (same (gTerm i t u) (Term.fixed hr 0)) (same (gTerm i t u) (Term.fixed hr (S 0)))
  · intro t ih i u
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,gMemZero,zeroExact]; exact Or.inl rfl
    · subst t
      rw [gMemNode,zeroExact,oneExact]
      split
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr rfl
          · exact ih a ((packedLT _ _).mp (nodeArg j a s)) i u
      · exact Or.inr rfl

theorem fBit : ∀ t i u : Q B, fMem i t u=0 ∨ fMem i t u=S 0 := by
  apply strongInduction (P:=fun t=>∀ i u, fMem i t u=0 ∨ fMem i t u=S 0)
  · apply allQ
    apply allQ
    have t := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have i := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.disj (same (fTerm i t u) (Term.fixed hr 0)) (same (fTerm i t u) (Term.fixed hr (S 0)))
  · intro t ih i u
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,fMemZero,zeroExact]; exact Or.inl rfl
    · subst t
      rw [fMemNode,zeroExact,oneExact]
      split
      · split
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · split
          · exact ih a ((packedLT _ _).mp (nodeArg j a s)) i u
          · exact Or.inl rfl
      · exact Or.inr rfl

theorem noGZero (i u : Q B) : ¬G i 0 u := by
  unfold G
  rw [←zeroExact B,gMemZero,zeroExact]
  exact Ne.symm (S_ne_zero _)

theorem noFZero (i u : Q B) : ¬F i 0 u := by
  unfold F
  rw [←zeroExact B,fMemZero,zeroExact]
  exact Ne.symm (S_ne_zero _)

theorem gNode (i j a t u : Q B) :
    G i (node j a t) u ↔ G i t u ∨ (¬tagBefore j i ∧ (a=u ∨ G i a u)) := by
  unfold G
  rw [gMemNode,zeroExact,oneExact]
  rcases gBit t i u with h|h
  · rw [h]
    simp only [Ne.symm (S_ne_zero (0 : Q B)),false_or]
    by_cases g : tagBefore j i <;> by_cases e : a=u <;>
      simp [g,e,Ne.symm (S_ne_zero (0 : Q B))]
  · rw [h]
    simp [S_ne_zero]

theorem fNode (i j a t u : Q B) :
    F i (node j a t) u ↔ F i t u ∨ (j=i ∧ a=u) ∨ (tagBefore i j ∧ F i a u) := by
  unfold F
  rw [fMemNode,zeroExact,oneExact]
  rcases fBit t i u with h|h
  · rw [h]
    simp only [Ne.symm (S_ne_zero (0 : Q B)),false_or]
    by_cases g : j=i
    · subst j
      have nt : ¬tagBefore i i := by
        rcases tagTri i i with ⟨_,h,_⟩|⟨h,h'⟩|⟨h',h⟩
        · exact h
        · exact False.elim (h' h)
        · exact False.elim (h' h)
      by_cases e : a=u <;> simp [nt,e,Ne.symm (S_ne_zero (0 : Q B))]
    · by_cases e : tagBefore i j <;> simp [g,e,Ne.symm (S_ne_zero (0 : Q B))]
  · rw [h]
    simp [S_ne_zero]

theorem gBound : ∀ t i u : Q B, G i t u→u < t := by
  apply strongInduction (P:=fun t=>∀ i u,G i t u→u < t)
  · apply allQ
    apply allQ
    have t := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have i := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (gSeen hr i t u) (seenLt u t)
  · intro t ih i u h
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noGZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      rcases (gNode _ _ _ _ _).mp h with h|⟨_,h|h⟩
      · exact Numerics.lt_trans (ih s hs i u h) hs
      · exact h ▸ ha
      · exact Numerics.lt_trans (ih a ha i u h) ha

theorem fBound : ∀ t i u : Q B, F i t u→u < t := by
  apply strongInduction (P:=fun t=>∀ i u,F i t u→u < t)
  · apply allQ
    apply allQ
    have t := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have i := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (fSeen hr i t u) (seenLt u t)
  · intro t ih i u h
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noFZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      rcases (fNode _ _ _ _ _).mp h with h|⟨_,h⟩|⟨_,h⟩
      · exact Numerics.lt_trans (ih s hs i u h) hs
      · exact h ▸ ha
      · exact Numerics.lt_trans (ih a ha i u h) ha

#print axioms gBound
#print axioms fBound
end
end ClassicalBuchholz.GeneralObject.Generators

namespace ClassicalBuchholz.GeneralObject.Generators
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]

theorem tagSeen {Y : Type} {a : Y→Assign.Map} {i j : Y→Q B}
    (hr : Rich a) (it : Term a i) (jt : Term a j) :
    Form B.table a (fun y=>tagBefore (i y) (j y)) :=
  (same (Term.two (TagInput.cmp (M:=Q B)) it jt) (Term.fixed hr (S 0))).iffOf
    (fun y=>by unfold tagBefore; rw [oneExact]; rfl)

theorem admittedSeen {Y : Type} {a : Y→Assign.Map} {i : Y→Q B}
    (hr : Rich a) (it : Term a i) :
    Form B.table a (fun y=>tagAdmitted (i y)) :=
  (same (Term.one (TagInput.valid (M:=Q B)) it) (Term.fixed hr (S 0))).iffOf
    (fun y=>by unfold tagAdmitted; rw [oneExact]; rfl)

theorem tagIrrefl (i : Q B) : ¬tagBefore i i := TagLaws.irrefl i

theorem tagAsymm {i j : Q B} (h : tagBefore i j) : ¬tagBefore j i :=
  fun g=>tagIrrefl i (tagTrans h g)

theorem gMono : ∀ t i j u : Q B, (i=j ∨ tagBefore i j) → G j t u → G i t u := by
  apply strongInduction (P:=fun t=>∀ i j u,(i=j ∨ tagBefore i j) → G j t u → G i t u)
  · apply allQ; apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    have j := (Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    have u := Term.here B (ext .nat (ext .nat (ext .nat base)))
    have hr := (((root.next .nat).next .nat).next .nat).next .nat
    exact Form.arr (Form.disj (same i j) (tagSeen hr i j))
      (Form.arr (gSeen hr j t u) (gSeen hr i t u))
  · intro t ih i j u le h
    rcases rawCases t with e|⟨k,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noGZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg k a s)
      have hs := (packedLT _ _).mp (nodeTail k a s)
      apply (gNode _ _ _ _ _).mpr
      rcases (gNode _ _ _ _ _).mp h with h|⟨hk,h|h⟩
      · exact Or.inl (ih s hs i j u le h)
      · exact Or.inr ⟨fun e=>hk (le.elim (fun le=>le ▸ e) (tagTrans e)),Or.inl h⟩
      · exact Or.inr ⟨fun e=>hk (le.elim (fun le=>le ▸ e) (tagTrans e)),Or.inr (ih a ha i j u le h)⟩

theorem fSubset : ∀ t i u : Q B, F i t u → G i t u := by
  apply strongInduction (P:=fun t=>∀ i u,F i t u → G i t u)
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have u := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (fSeen hr i t u) (gSeen hr i t u)
  · intro t ih i u h
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noFZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      apply (gNode _ _ _ _ _).mpr
      rcases (fNode _ _ _ _ _).mp h with h|⟨e,huEq⟩|⟨hij,h⟩
      · exact Or.inl (ih s hs i u h)
      · subst j
        exact Or.inr ⟨tagIrrefl _,Or.inl huEq⟩
      · exact Or.inr ⟨tagAsymm hij,Or.inr (ih a ha i u h)⟩

theorem fNested : ∀ t i j u v : Q B, tagBefore i j → F j t u → F i u v → F i t v := by
  apply strongInduction (P:=fun t=>∀ i j u v,tagBefore i j → F j t u → F i u v → F i t v)
  · apply allQ; apply allQ; apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have j := (Term.here B (ext .nat (ext .nat base))).old (s:=.nat) |>.old (s:=.nat)
    have u := (Term.here B (ext .nat (ext .nat (ext .nat base)))).old (s:=.nat)
    have v := Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))
    have hr := ((((root.next .nat).next .nat).next .nat).next .nat).next .nat
    exact Form.arr (tagSeen hr i j) (Form.arr (fSeen hr j t u)
      (Form.arr (fSeen hr i u v) (fSeen hr i t v)))
  · intro t ih i j u v h hu hv
    rcases rawCases t with e|⟨k,a,s,e⟩
    · rw [e,zeroExact] at hu
      exact False.elim (noFZero _ _ hu)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg k a s)
      have hs := (packedLT _ _).mp (nodeTail k a s)
      apply (fNode _ _ _ _ _).mpr
      rcases (fNode _ _ _ _ _).mp hu with hu|⟨e,hu⟩|⟨hjk,hu⟩
      · exact Or.inl (ih s hs i j u v h hu hv)
      · subst k
        subst u
        exact Or.inr (Or.inr ⟨h,hv⟩)
      · exact Or.inr (Or.inr ⟨tagTrans h hjk,ih a ha i j u v h hu hv⟩)

theorem gNested : ∀ t i u v : Q B, G i t u → G i u v → G i t v := by
  apply strongInduction (P:=fun t=>∀ i u v,G i t u → G i u v → G i t v)
  · apply allQ; apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    have u := (Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    have v := Term.here B (ext .nat (ext .nat (ext .nat base)))
    have hr := (((root.next .nat).next .nat).next .nat).next .nat
    exact Form.arr (gSeen hr i t u) (Form.arr (gSeen hr i u v) (gSeen hr i t v))
  · intro t ih i u v hu hv
    rcases rawCases t with e|⟨k,a,s,e⟩
    · rw [e,zeroExact] at hu
      exact False.elim (noGZero _ _ hu)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg k a s)
      have hs := (packedLT _ _).mp (nodeTail k a s)
      apply (gNode _ _ _ _ _).mpr
      rcases (gNode _ _ _ _ _).mp hu with hu|⟨hk,e|hu⟩
      · exact Or.inl (ih s hs i u v hu hv)
      · subst u
        exact Or.inr ⟨hk,Or.inr hv⟩
      · exact Or.inr ⟨hk,Or.inr (ih a ha i u v hu hv)⟩

#print axioms gMono
#print axioms fSubset
#print axioms fNested
#print axioms gNested
end
end ClassicalBuchholz.GeneralObject.Generators
