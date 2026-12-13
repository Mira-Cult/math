import Z2Reply97Producer
import Z2Reply97CountedCaller
import Z2Reply97RefundCaller
import Z2Reply97Fence
import Z2Reply97Warm
import Z2Reply97Install
import Z2Reply97Boot

namespace Z2Reply97Final
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Normal
open Z2Reply97Local Z2Reply97Ownership Z2Reply97DonorBinding Z2Reply97Detour
open Z2CanonicalCut Z2PhysicalSelection
open Z2ExactPackedGrowth Z2PackedRestart NearPackedReassembly NearPackedCut Z2LexicalBM4Shadow
open NearWarmLink NearFirstFence
open Z2Reply97Producer Z2PackedRecurrence
open NearTrailingXR NearXRCommitted

theorem donorHeadSafe {t pre q : Int→Nat} {a : Nat→Int} {j i w : Nat} {d o : Int}
    (g : NonWarmCut t a w i d)
    (e : Z2Prelude93DonorAdmission.Entry t pre q a j i d o) :
    q (a j+1)=1 ∨ q (a j+1)=2 := by
  by_cases z : j=0
  · subst j
    left
    simpa [g.layout.root,g.layout.first] using e.strictHeading 1 (by decide) (by have := g.nonWarm; omega)
  · right
    have jl := e.pivotIndex
    obtain ⟨n,x⟩ := g.layout.firstX j (by omega) (by have := g.index; omega)
    rw [e.pivot _ (by omega) n,x]
    simp

theorem growSafe {H k : Nat} {A B : Matrix} {q : Config}
    (pos : 0 < H) (G : Graph H A q) (pops : DropRun A k B)
    (above : 2 < B.length) (pivot : topAt B (B.length-1)≠none) :
    ∃ n q', 0 < n ∧ Bound (normalConfig q) n (normalConfig q') ∧ Graph H (expand B 1) q' := by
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
  have counted := Z2Reply97CountedCaller.fromGraphCutSafe g
  have choose := Z2Reply97RefundCaller.refundNative g
  have dt := detourFirst (donorHeadSafe g (Z2Prelude93DonorAdmission.exactEntry g)) charged donor
  have run := (counted.1.comp choose).comp dt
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
    ∃ t d, 0<t ∧ Bound (normalConfig q) t (normalConfig d) ∧ Graph (H+1) (restart (H+1)) d := by
  obtain ⟨r,s,a,Hval,c,own⟩ := F
  have cleanup := (Z2Reply97Fence.cleanupSafe r s a own).1
  have warm := Z2Reply97Warm.warmSafe r
  have stock := Z2Reply97Install.installSafe r
  have h := (cleanup.comp warm).comp stock
  rw [show r+s+4+(4*r+15)+(2*r*r+18*r+39)=2*r*r+23*r+s+58 by omega] at h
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


theorem bootSafe : ∃ d, Bound tagged.initial 35 (normalConfig d) ∧ Graph 1 (restart 1) d := by
  have e : Z2Prelude93BootExact.firstTape=install 1 := by
    funext x
    have h : (2≤x ∧ x<3 ∨ 6≤x ∧ x<7) ↔ x=2 ∨ x=6 := by omega
    simp [Z2Prelude93BootExact.firstTape,install,h]
  have h := Z2Reply97Boot.bootOwned
  rw [e] at h
  exact ⟨C 19 7 (install 1),h,graphInstalled 1 (by decide)⟩

theorem toFenceSafe (h : Nat) (pos : 0<h)
    {n a c} (f : FirstFence a n (seed h)) (g : Graph h a c) :
    ∃ t d, Bound (normalConfig c) t (normalConfig d) ∧ Fence h d := by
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
      exact ⟨0,c,⟨rfl,by intro i empty; omega⟩,fence pos g pops⟩
    | grow pops above pivot =>
      obtain ⟨t,d,_,native,pd⟩ := growSafe pos g pops above pivot
      obtain ⟨u,e,last,fe⟩ := ih _ (by omega) rem pd
      exact ⟨t+u,e,native.comp last,fe⟩

theorem epochsSafe (h k : Nat) (pos : 0<h) {c : Config}
    (g : Graph h (restart h) c) :
    ∃ t d, k≤t ∧ Bound (normalConfig c) t (normalConfig d) ∧ Graph (h+k) (restart (h+k)) d := by
  induction k generalizing h c with
  | zero => exact ⟨0,c,by omega,⟨rfl,by intro i e; omega⟩,g⟩
  | succ k ih =>
    obtain ⟨n,stop⟩ := restartFinite h pos
    obtain ⟨a,x,t₁,fx⟩ := toFenceSafe h pos stop g
    obtain ⟨b,y,bp,t₂,ry⟩ := registerSafe fx
    obtain ⟨d,z,kd,t₃,rz⟩ := ih (h+1) (by omega) ry
    have eq : h+1+k = h+(k+1) := by omega
    refine ⟨a+b+d,z,by omega,?_,eq ▸ rz⟩
    exact (t₁.comp t₂).comp t₃


theorem coverFromBlank (n : Nat) :
    ∃ k>n, ∃ c, Bound tagged.initial k (normalConfig c) ∧ c.status=.running := by
  obtain ⟨c,b,g⟩ := bootSafe
  obtain ⟨t,d,le,ep,G⟩ := epochsSafe 1 (n+1) (by decide) g
  have live : d.status=.running := by
    obtain ⟨_,_,eq,_,_,_⟩ := G
    rw [eq]
  exact ⟨35+t,by omega,d,b.comp ep,live⟩

theorem ownedOnBlank : OwnedOnBlank :=
  ownedOfCover fun n=>by
    obtain ⟨k,h,c,run,_⟩ := coverFromBlank n
    exact ⟨k,h,normalConfig c,run⟩

theorem sourcePaid : ∀ n, Paid raw94 (observation94.run n) := by
  apply paidOnBlank_of_liveOnBlank
  intro n
  obtain ⟨k,hi,c,g,l⟩ := coverFromBlank n
  have h : tagged.run k=normalConfig c := g.1
  rw [taggedRun] at h
  have e : observation94.run k=(normalConfig c).2 := congrArg Prod.snd h
  apply run_live_of_later raw94 22 (show n≤k by omega)
  change (observation94.run k).status=.running
  rw [e]
  exact l

theorem exactPrefix (n : Nat) : observation97.emittedPrefix n=observation94.emittedPrefix n :=
  (conditionalAlignment sourcePaid ownedOnBlank n).2

theorem allPaid (n : Nat) : Paid raw97 (observation97.run n) :=
  conditionalPaid sourcePaid ownedOnBlank n

end Z2Reply97Final
#print axioms Z2Reply97Final.ownedOnBlank
#print axioms Z2Reply97Final.exactPrefix
#print axioms Z2Reply97Final.allPaid
