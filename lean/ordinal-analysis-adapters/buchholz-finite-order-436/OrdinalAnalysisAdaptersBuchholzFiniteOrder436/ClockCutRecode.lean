import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterCutHost
import FiniteOrderCollapsing.ClockNativeCuts
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Batch
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host

/-- Numerical decoding of the common nested left-associated finite roster. -/
def blockDecode : (n : Nat)→Nat→Option (Fin (n+1)×Nat)
  | 0,c=>some (⟨0,by omega⟩,c)
  | n+1,c=>
    let i:=(decode c).1
    let v:=(decode c).2
    if i=0 then
      (blockDecode n v).map (fun p=>(⟨p.1.val,by have :=p.1.isLt;omega⟩,p.2))
    else if i=2 then some (⟨n+1,by omega⟩,v)
    else none

theorem blockDecodeEncode (n : Nat) (i : Fin (n+1)) (p : Nat) :
    blockDecode n (blockCode n i p)=some (i,p) := by
  induction n with
  | zero => have e:i=⟨0,by omega⟩:=Fin.ext (by omega);subst i;rfl
  | succ n ih =>
    unfold blockCode
    by_cases h:i.val<n+1
    · rw [dite_eq_left h,blockDecode,decoded]
      simp only [ite_true,ih,Option.map_some]
    · rw [dite_eq_right h,blockDecode,decoded]
      simp only [Nat.reduceEqDiff,ite_false,ite_true]
      have e:i=⟨n+1,by omega⟩:=Fin.ext (by change i.val=n+1;omega)
      rw [e]

theorem blockEncodeDecode (n c : Nat) {i : Fin (n+1)} {p : Nat}
    (h : blockDecode n c=some (i,p)) : blockCode n i p=c := by
  induction n generalizing c p with
  | zero =>
    unfold blockDecode at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact h.2.symm
  | succ n ih =>
    let t:=(decode c).1
    let u:=(decode c).2
    have e:encode t u=c:=encoded c
    rw [←e,blockDecode,decoded] at h
    by_cases ht:t=0
    · simp only [ht,ite_true] at h
      cases hd:blockDecode n u with
      | none=>simp [hd] at h
      | some j=>
        rcases j with ⟨j,q⟩
        simp only [hd,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        unfold blockCode
        rw [dite_eq_left j.isLt,ih u hd,←ht,e]
    · by_cases ht':t=2
      · simp only [ht,ht',Nat.reduceEqDiff,ite_false,ite_true,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨hi,hp⟩:=h
        subst i
        subst p
        unfold blockCode
        rw [dite_eq_right (Nat.lt_irrefl _),←ht',e]
      · simp [ht,ht'] at h

def recodeCut (n m : Nat) (h : n≤m) (c : Nat) : Option Nat :=
  let i:=(decode c).1
  let p:=(decode c).2
  if i=0 then some c else if i=2 then
    (blockDecode n p).map (fun x=>encode 2 (blockCode m ⟨x.1.val,by have :=x.1.isLt;omega⟩ x.2))
  else none

theorem recodeNat (n m : Nat) (h : n≤m) (p : Nat) :
    recodeCut n m h (encode 0 p)=some (encode 0 p) := by
  unfold recodeCut
  rw [decoded]
  rfl

theorem recodeBlock (n m : Nat) (h : n≤m) (i : Fin (n+1)) (p : Nat) :
    recodeCut n m h (encode 2 (blockCode n i p))=some (encode 2 (blockCode m ⟨i.val,by have :=i.isLt;omega⟩ p)) := by
  unfold recodeCut
  rw [decoded]
  simp only [Nat.reduceEqDiff,ite_true,ite_false,blockDecodeEncode,Option.map_some]

variable (K : Codes) (G : Grammar K)
theorem recodeFixedExact (g n m : Nat) (h : n≤m) (x : JLabel K G g n) :
    recodeCut n m h (clockEncode K G g n x)=
      some (clockEncode K G g m (((fixedToFixed g n m h).component (A1 K G)).embed x)) := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>exact recodeNat n m h _
  | true=>
    rcases x with ⟨i,x⟩
    exact recodeBlock n m h i.down (payloadEncode K G g i.down.val x)

theorem recodeMasterExact (n m : Nat) (h : n≤m) (x : MasterLabel K G n) :
    recodeCut n m h (masterEncode K G n x)=
      some (masterEncode K G m (((masterToMaster n m h).component (A1 K G)).embed x)) := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>exact recodeNat n m h _
  | true=>
    rcases x with ⟨⟨i,j⟩,x⟩
    exact recodeBlock n m h i.down (rowEncode K G i.down.val ⟨j,x⟩)

#print axioms recodeFixedExact
#print axioms recodeMasterExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

