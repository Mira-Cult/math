import Z2DirectStockIngress
import Z2DirectStockConditionalFinal
import Z2SourceScheduledProducer
import Z2DirectStockInitialPaint
import Z2DirectStockSchedule
namespace Z2DirectStockCompleteGrow
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2CanonicalCut Z2PhysicalSelection Z2ExactPackedGrowth Z2PackedRestart
open NearPackedCut NearPackedReassembly NearWarmLink NearFirstFence
open Z2LexicalBM4Shadow Z2PackedRecurrence NearTrailingXR NearXRCommitted
open Z2SourceScheduledProducer (producer)
open Z2DonorSchedule93Exact (committed)
open Z2DirectStockDonorPaint (encode commit)
open Z2DirectStockInitialPaint (data ingressPaint)
open Z2DonorPredecessor93 (initialOwned scheduleOwned)
open Z2Prelude93DonorAdmission (donorTape)
open Z2DirectStockConditionalEpoch (PTrace Grow)
open Z2DirectStockRefundCaller (outPaint)
open Z2DirectStockCanonical (paint)

theorem grow {H k : Nat} {A B : Matrix} {q : Config}
    (pos : 0 < H) (G : Graph H A q) (pops : DropRun A k B)
    (above : 2 < B.length) (pivot : topAt B (B.length-1)≠none) :
    ∃ n q', 0 < n ∧ PTrace q n q' [] ∧ Graph H (expand B 1) q' := by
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
  obtain ⟨E',next,n,aa,pre,atE',sched,lane,head,canonical,plan⟩ := producer g ctx len code
  let out := committed next (a i) n
  obtain ⟨_,cold,_,_,_,_⟩ := Z2DirectStockIngress.fromGraphToDonor g
  have own := initialOwned g
  have finalOwned := scheduleOwned sched own
  let j := i - (offsets t (a i) d).length
  let v0 := donorTape t a i d
  have active : v0 (a j+1)=1 ∨ v0 (a j+1)=2 := by
    have entry := Z2Prelude93DonorAdmission.exactEntry g
    have less : j < i := entry.pivotIndex
    by_cases zero : j=0
    · have p := entry.strictHeading 1 (show j<1 by omega) (by omega)
      have e : a j+1=a 1 := by rw [zero,g.layout.root,g.layout.first]; decide
      rw [e]
      exact .inl p
    · have index := g.index
      obtain ⟨lo,x⟩ := g.layout.firstX j (by omega) (by omega)
      have p := entry.pivot (a j+1) (show a j<a j+1 by omega) lo
      simp only [x,show (2:Nat)≠3 by decide,and_false,if_false] at p
      exact .inr p
  obtain ⟨p,work⟩ := Z2DirectStockSchedule.runHot sched own active
  have leftData (x : Int) (lt : x<a i) : next x∈[0,2,3,6] := by
    have old := Z2DonorCommittedWord.commitBefore (v:=next) (n:=n) lt
    rw [←old]
    exact data canonical x
  have finish := commit (t:=next) (h:=a i) n lane.cutoff leftData
    (by rw [←atE']; exact lane.right)
    (by rw [←atE']; exact finalOwned.rods)
    (by rw [←atE']; exact lane.blank)
  rw [←atE'] at finish
  rw [ingressPaint g] at cold
  have run := (cold.comp work).comp finish
  have enc := committedEncoding ctx code plan
  rw [ve] at head canonical enc
  change PTrace (C 19 (a A.length) t) _ (C 19 E' out) [] at run
  refine ⟨_,C 19 E' out,by omega,run,?_,?_,?_,?_,?_,?_⟩
  · exact out
  · exact aa
  · rw [head]
  · exact canonical
  · exact fixedExpand above fixed
  · exact enc



theorem growAll : Grow := fun h a b c d=>grow h a b c d

theorem recurrenceAndPaid :
    PRE0Recurs Z2DirectStockConditionalFinal.target ∧
      ∀ i, Paid Z2DirectStockCold.raw (Z2DirectStockConditionalFinal.target.run i) :=
  Z2DirectStockConditionalFinal.recurrenceAndPaid growAll

theorem exactPrefix (k : Nat) :
    ∃ n d, k≤n ∧ Leg Z2DirectStockCold.raw (Config.blank 0) n d (List.replicate (k+1) 0) ∧ d.status=.running :=
  Z2DirectStockConditionalFinal.traces growAll k

end Z2DirectStockCompleteGrow
#print axioms Z2DirectStockCompleteGrow.recurrenceAndPaid
#print axioms Z2DirectStockCompleteGrow.exactPrefix
