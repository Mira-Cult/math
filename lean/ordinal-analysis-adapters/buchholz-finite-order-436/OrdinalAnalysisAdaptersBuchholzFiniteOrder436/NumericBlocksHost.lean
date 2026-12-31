import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericSumHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedHistoryHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis
open ClassicalBuchholz.DecoratedWordNumeric.Host
open FiniteTrace.ClockNative

abbrev block (g d : Nat) := Codes.prefixed (Codes.history g d) Codes.empty

def blockCode : (n : Nat)→Fin (n+1)→Nat→Nat
  | 0,_,p=>p
  | n+1,i,p=>if h:i.val<n+1 then encode 0 (blockCode n ⟨i.val,h⟩ p) else encode 2 p

theorem blockSupport (g n : Nat) (i : Fin (n+1)) (a p : Nat) :
    at2 (Codes.clockBlocks g n).support a (blockCode n i p)=at2 (block g i.val).support a p := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    rw [e];rfl
  | succ n ih =>
    unfold blockCode Codes.clockBlocks Codes.sum
    split
    next h =>
      rw [supportSumNat,ite_eq_left rfl]
      exact ih ⟨i.val,h⟩
    next h =>
      rw [supportSumNat]
      have e:i.val=n+1:=by omega
      rw [e]
      simp

theorem blockValid (r : PR 3) (q g n : Nat) (i : Fin (n+1)) (p : Nat) :
    at2 ((Codes.clockBlocks g n).valid r) q (blockCode n i p)=at2 ((block g i.val).valid r) q p := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    rw [e];rfl
  | succ n ih =>
    unfold blockCode Codes.clockBlocks Codes.sum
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

theorem blockBefore (r : PR 3) (q g n : Nat) (i j : Fin (n+1)) (p v : Nat) :
    at3 ((Codes.clockBlocks g n).before r) q (blockCode n i p) (blockCode n j v)=1↔
      i.val<j.val∨i=j∧at3 ((block g i.val).before r) q p v=1 := by
  induction n with
  | zero =>
    have e:i.val=0:=by omega
    have f:j.val=0:=by omega
    have ij:i=j:=Fin.ext (e.trans f.symm)
    simp [blockCode,Codes.clockBlocks,e,f,ij]
  | succ n ih =>
    unfold blockCode Codes.clockBlocks Codes.sum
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

theorem blockSurj (r : PR 3) (q g n c : Nat) (hv : at2 ((Codes.clockBlocks g n).valid r) q c=1) :
    ∃ i : Fin (n+1),∃ p,blockCode n i p=c∧at2 ((block g i.val).valid r) q p=1 := by
  induction n generalizing c with
  | zero=>exact ⟨⟨0,by omega⟩,c,rfl,hv⟩
  | succ n ih=>
    let i:Nat:=(decode c).1
    let p:Nat:=(decode c).2
    have e:encode i p=c:=encoded c
    rw [←e] at hv
    unfold Codes.clockBlocks Codes.sum at hv
    rw [cutValidNat,validSumNat] at hv
    by_cases h0:i=0
    · have hv' : at2 ((Codes.clockBlocks g n).valid r) q p=1:=by simpa [h0] using hv
      obtain ⟨j,v,hej,hv⟩:=ih p hv'
      let ji : Fin (n+2):=⟨j.val,by omega⟩
      refine ⟨ji,v,?_,hv⟩
      unfold blockCode
      rw [dite_eq_left j.isLt]
      change encode 0 (blockCode n j v)=c
      rw [hej,←h0,e]
    · by_cases h2:i=2
      · have hv' : at2 ((block g (n+1)).valid r) q p=1:=by simpa [h2] using hv
        refine ⟨⟨n+1,by omega⟩,p,?_,hv'⟩
        unfold blockCode
        rw [dite_eq_right (Nat.lt_irrefl _),←h2,e]
      · exfalso
        by_cases h1:i=1 <;> simp [h0,h1,h2] at hv

theorem omegaValid (r : PR 3) (p a : Nat) : at2 (Codes.omega.valid r) p a=1 := by
  unfold Codes.omega at2
  rw [oneE]
  unfold at1
  rw [incE,Equations.zero]
  rfl

theorem omegaSupport (p a : Nat) : at2 Codes.omega.support p a=0 := by
  unfold Codes.omega at2
  rw [Equations.zero]
  rfl

theorem omegaBefore (r : PR 3) (p a b : Nat) : at3 (Codes.omega.before r) p a b=1↔a<b := by
  unfold Codes.omega numericBefore at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.incE,Aperture.PRA.Equations.zero,Aperture.PRA.Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,nativePackedLT]
  change (if a<b then 1 else 0)=1↔_
  by_cases h:a<b <;> simp [h]

#print axioms blockBefore
#print axioms blockSurj
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
