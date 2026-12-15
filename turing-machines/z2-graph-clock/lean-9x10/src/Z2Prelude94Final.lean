import Z2Prelude94Producer
import Z2Prelude94CountedCaller
import Z2Prelude94RefundCaller
import Z2Prelude94Fence
namespace Z2Prelude94Final
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace
open Z2CanonicalCut Z2PhysicalSelection
open Z2ExactPackedGrowth Z2PackedRestart NearPackedReassembly NearPackedCut Z2LexicalBM4Shadow
open NearWarmLink NearFirstFence
open Z2Prelude94Producer Z2PackedRecurrence Z2Prelude94Safety Z2Prelude94Transport
open NearTrailingXR NearXRCommitted

theorem growSafe {H k : Nat} {A B : Matrix} {q : Config}
    (pos : 0 < H) (G : Graph H A q) (pops : DropRun A k B)
    (above : 2 < B.length) (pivot : topAt B (B.length-1)≠none) :
    ∃ n q', 0 < n ∧ Trace q n q' [] ∧ Graph H (expand B 1) q' := by
  obtain ⟨t,a,rfl,canon,root,rep⟩ := G
  obtain ⟨i,d,site,l,u,r,tail⟩ := physicalLastLive canon root.1 pos rep
  obtain ⟨_,cutEq⟩ := matchCut root.1 site pops (Or.inr pivot)
  have takeLen : (A.take (i+1)).length=i+1 := (packedCut root.1 site).2.1
  have e : B.length=i+1 := by rwa [cutEq]
  have high : 2 ≤ i := by omega
  let g : NonWarmCut t a A.length i d := ⟨canon,high,site.existsCol,l,u,r,tail⟩
  have fixed : Z2ArchiveShape.Fixed H B := by rw [cutEq]; exact takeFixed root (by omega)
  have repB : Encodes B (body t a) := by rw [cutEq]; exact takeEncoding rep _
  obtain ⟨v,ve⟩ := validRooted fixed
  have live : topAt v.raw i≠none := by rw [ve,← show B.length-1=i by omega]; exact pivot
  obtain ⟨ctx,len⟩ := contextAt (v:=v) (by rw [ve,e]) live
  have code : Encodes v.raw (body t a) := by rw [ve]; exact repB
  obtain ⟨E',out,steps,aa,pre,charged,donor,head,canonical,plan⟩ := producer g ctx len code
  have counted := Z2Prelude94CountedCaller.fromGraphCutSafe g
  have choose := Z2Prelude94RefundCaller.refundNative g
  have run := (counted.comp choose).comp donor
  have enc := committedEncoding ctx code plan
  rw [ve] at head canonical enc
  refine ⟨_,_,by omega,run,?_,?_,?_,?_,?_,?_⟩
  · exact out
  · exact aa
  · rw [head]
  · exact canonical
  · exact fixedExpand above fixed
  · exact enc


set_option maxRecDepth 10000 in
theorem registerSafe {H : Nat} {q : Config} (F : Fence H q) :
    ∃ t d, 0<t ∧ Trace q t d [0] ∧ Graph (H+1) (restart (H+1)) d := by
  obtain ⟨r,s,a,Hval,c,own⟩ := F
  have h := Z2Prelude94Fence.allWarm r s a own
  have shape : Z2Restart93Exact.restarted r=install (r+2) := by
    funext x
    rw [Z2Restart93Exact.restartWord]
    simp [install,show (r:Int)+2+2=(r:Int)+4 by omega,
      show (r:Int)+2+3=(r:Int)+5 by omega,show (r:Int)+2+4=(r:Int)+6 by omega,
      show (r:Int)+2+5=(r:Int)+7 by omega,show 2*((r:Int)+2)+5=2*(r:Int)+9 by omega]
  have head : 2*(r:Int)+9=2*((r+2:Nat):Int)+5 := by omega
  rw [shape,head] at h
  have Heq : H+1=r+2 := by omega
  refine ⟨2*r*r+23*r+s+58,C 19 (2*((r+2:Nat):Int)+5) (install (r+2)),by omega,?_,?_⟩
  · rw [c]
    exact h
  · rw [Heq]
    exact graphInstalled (r+2) (by omega)


theorem bootSafe : ∃ d, Trace (Config.blank 22) 35 d [] ∧ Graph 1 (restart 1) d := by
  have e : Z2Prelude93BootExact.firstTape=install 1 := by
    funext x
    have h : (2≤x ∧ x<3 ∨ 6≤x ∧ x<7) ↔ x=2 ∨ x=6 := by omega
    simp [Z2Prelude93BootExact.firstTape,install,h]
  have h := Z2Prelude93BootExact.exactBoot
  rw [e] at h
  exact ⟨C 19 7 (install 1),⟨h,exactColdGate⟩,graphInstalled 1 (by decide)⟩

theorem toFenceSafe (h : Nat) (pos : 0<h)
    {n a c} (f : FirstFence a n (seed h)) (g : Graph h a c) :
    ∃ t d, Trace c t d [] ∧ Fence h d := by
  induction n using Nat.strong_induction_on generalizing a c with
  | h n ih =>
    obtain ⟨k,b,le,l,rem⟩ := firstLeg f
    cases l with
    | fence pops w =>
      have o := NearFirstFence.exact rem
      have zero : n-k=0 := by
        by_contra bad
        have impossible := o.2.2 0 (by omega)
        change 2<b.length at impossible
        omega
      have eq : b=seed h := by simpa [zero,NearCapOneTermination.walk] using o.1
      subst b
      exact ⟨0,c,⟨⟨rfl,rfl⟩,by intro i empty; omega⟩,fence pos g pops⟩
    | grow pops above pivot =>
      obtain ⟨t,d,_,native,pd⟩ := growSafe pos g pops above pivot
      obtain ⟨u,e,last,fe⟩ := ih _ (by omega) rem pd
      exact ⟨t+u,e,native.comp last,fe⟩

theorem epochsSafe (h k : Nat) (pos : 0<h) {c : Config}
    (g : Graph h (restart h) c) :
    ∃ t d, k≤t ∧ Trace c t d (List.replicate k 0) ∧ Graph (h+k) (restart (h+k)) d := by
  induction k generalizing h c with
  | zero => exact ⟨0,c,by omega,⟨⟨rfl,rfl⟩,by intro i e; omega⟩,g⟩
  | succ k ih =>
    obtain ⟨n,stop⟩ := restartFinite h pos
    obtain ⟨a,x,t₁,fx⟩ := toFenceSafe h pos stop g
    obtain ⟨b,y,bp,t₂,ry⟩ := registerSafe fx
    obtain ⟨d,z,kd,t₃,rz⟩ := ih (h+1) (by omega) ry
    have eq : h+1+k = h+(k+1) := by omega
    refine ⟨a+b+d,z,by omega,?_,eq ▸ rz⟩
    simpa [List.replicate_succ] using (t₁.comp t₂).comp t₃

theorem allSafe (n : Nat) : SafeEdge (sys93.run n) := by
  obtain ⟨c,boot,g⟩ := bootSafe
  obtain ⟨t,d,le,ep,_⟩ := epochsSafe 1 (n+1) (by decide) g
  exact (boot.comp ep).2 n (by omega)

theorem recurrenceAndPaid :
    PRE0Recurs sys94 ∧ ∀ n, Paid Z2Prelude94Chart.raw94 (sys94.run n) :=
  conditionalRecurrence allSafe

theorem exactPrefix (n : Nat) :
    sys94.emittedPrefix n=sys93.emittedPrefix n :=
  (refinement allSafe n).2

end Z2Prelude94Final
#print axioms Z2Prelude94Final.recurrenceAndPaid
#print axioms Z2Prelude94Final.exactPrefix
