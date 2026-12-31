import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinMasterCutStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericBlocksHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
theorem rosterSupport (F : Nat→Codes) (n : Nat) (i : Fin (n+1)) (a p : Nat) :
    at2 (Codes.natBlocks F n).support a (blockCode n i p)=at2 (F i.val).support a p := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    rw [e];rfl
  | succ n ih =>
    unfold blockCode Codes.natBlocks Codes.sum
    split
    next h =>
      rw [supportSumNat,ite_eq_left rfl]
      exact ih ⟨i.val,h⟩
    next h =>
      rw [supportSumNat]
      have e:i.val=n+1:=by omega
      rw [e]
      simp

theorem rosterValid (r : PR 3) (F : Nat→Codes) (q n : Nat) (i : Fin (n+1)) (p : Nat) :
    at2 ((Codes.natBlocks F n).valid r) q (blockCode n i p)=at2 ((F i.val).valid r) q p := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    rw [e];rfl
  | succ n ih =>
    unfold blockCode Codes.natBlocks Codes.sum
    split
    next h =>
      rw [cutValidNat,validSumNat]
      simp only [Nat.reduceEqDiff,ite_false,ite_true]
      exact ih ⟨i.val,h⟩
    next h =>
      rw [cutValidNat,validSumNat]
      have e:i.val=n+1:=by omega
      rw [e]
      simp

theorem rosterBefore (r : PR 3) (F : Nat→Codes) (q n : Nat) (i j : Fin (n+1)) (p v : Nat) :
    at3 ((Codes.natBlocks F n).before r) q (blockCode n i p) (blockCode n j v)=1↔
      i.val<j.val∨i=j∧at3 ((F i.val).before r) q p v=1 := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    have f:j.val=0:=by omega
    have ij:i=j:=Fin.ext (e.trans f.symm)
    simp [blockCode,Codes.natBlocks,e,f,ij]
  | succ n ih =>
    unfold blockCode Codes.natBlocks Codes.sum
    by_cases hi:i.val<n+1 <;> by_cases hj:j.val<n+1
    · rw [dite_eq_left hi,dite_eq_left hj,beforeSumNat]
      simp only [Nat.lt_irrefl,ite_false,ite_true]
      rw [ih]
      constructor
      · rintro (lt|⟨eq,h⟩)
        · exact Or.inl lt
        · exact Or.inr ⟨Fin.ext (congrArg (fun x : Fin (n+1)=>x.val) eq),h⟩
      · rintro (lt|⟨eq,h⟩)
        · exact Or.inl lt
        · exact Or.inr ⟨Fin.ext (congrArg (fun x : Fin (n+2)=>x.val) eq),h⟩
    · rw [dite_eq_left hi,dite_eq_right hj,beforeSumNat]
      have lt:i.val<j.val:=by omega
      simp [lt]
    · rw [dite_eq_right hi,dite_eq_left hj,beforeSumNat]
      have nlt:¬i.val<j.val:=by omega
      have ne:i≠j:=fun e=>hi (e ▸ hj)
      simp [nlt,ne]
    · rw [dite_eq_right hi,dite_eq_right hj,beforeSumNat]
      have e:i.val=n+1:=by omega
      have f:j.val=n+1:=by omega
      have ij:i=j:=Fin.ext (e.trans f.symm)
      simp [e,f,ij]

theorem rosterSurj (r : PR 3) (F : Nat→Codes) (q n c : Nat) (hv : at2 ((Codes.natBlocks F n).valid r) q c=1) :
    ∃ i : Fin (n+1),∃ p,blockCode n i p=c∧at2 ((F i.val).valid r) q p=1 := by
  induction n generalizing c with
  | zero=>exact ⟨⟨0,by omega⟩,c,rfl,hv⟩
  | succ n ih=>
    let i:Nat:=(decode c).1
    let p:Nat:=(decode c).2
    have e:encode i p=c:=encoded c
    rw [←e] at hv
    unfold Codes.natBlocks Codes.sum at hv
    rw [cutValidNat,validSumNat] at hv
    by_cases h0:i=0
    · have hv' : at2 ((Codes.natBlocks F n).valid r) q p=1:=by simpa [h0] using hv
      obtain ⟨j,v,hej,hv⟩:=ih p hv'
      let ji : Fin (n+2):=⟨j.val,by omega⟩
      refine ⟨ji,v,?_,hv⟩
      unfold blockCode
      rw [dite_eq_left j.isLt]
      change encode 0 (blockCode n j v)=c
      rw [hej,←h0,e]
    · by_cases h2:i=2
      · have hv' : at2 ((F (n+1)).valid r) q p=1:=by simpa [h2] using hv
        refine ⟨⟨n+1,by omega⟩,p,?_,hv'⟩
        unfold blockCode
        rw [dite_eq_right (Nat.lt_irrefl _),←h2,e]
      · exfalso
        by_cases h1:i=1 <;> simp [h0,h1,h2] at hv


#print axioms rosterBefore
#print axioms rosterSurj
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
