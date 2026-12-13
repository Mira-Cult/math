import Z2DirectStockCanonical
namespace Z2DirectStockConditionalEpoch
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2PackedRecurrence (Fence fence)
open Z2ExactPackedGrowth Z2DirectStockCanonical
open NearPackedCut NearPackedReassembly NearFirstFence NearWarmLink Z2LexicalBM4Shadow

def pc (c : Config) := C 11 c.head (paint c.tape)
abbrev PTrace (c : Config) (n : Nat) (d : Config) (w : List Nat) :=
  Trace (pc c) n (pc d) w

/-- Unpaid obligation: nonwarm loop, including authenticated donor and real insertion. -/
def Grow : Prop :=
  ∀ {H k : Nat} {A B : Matrix} {q : Config},
    0<H → Graph H A q → DropRun A k B → 2<B.length →
    topAt B (B.length-1)≠none →
    ∃ n q', 0<n ∧ PTrace q n q' [] ∧ Graph H (expand B 1) q'

theorem register {H : Nat} {q : Config} (F : Fence H q) :
    ∃ n d, 0<n ∧ PTrace q n d [0] ∧ Graph (H+1) (restart (H+1)) d := by
  obtain ⟨n,E,t,pos,trace,graph⟩ := Z2DirectStockCanonical.register F
  exact ⟨n,C 19 E t,pos,trace,graph⟩

theorem toFence (grow : Grow) (h : Nat) (pos : 0<h)
    {n a c} (f : FirstFence a n (seed h)) (g : Graph h a c) :
    ∃ t d, PTrace c t d [] ∧ Fence h d := by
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
      exact ⟨0,c,⟨rfl,rfl⟩,fence pos g pops⟩
    | grow pops above pivot =>
      obtain ⟨t,d,_,native,pd⟩ := grow pos g pops above pivot
      obtain ⟨u,e,last,fe⟩ := ih _ (by omega) rem pd
      exact ⟨t+u,e,native.comp last,fe⟩

theorem epochs (grow : Grow) (h k : Nat) (pos : 0<h) {c : Config}
    (g : Graph h (restart h) c) :
    ∃ t d, k≤t ∧ PTrace c t d (List.replicate k 0) ∧ Graph (h+k) (restart (h+k)) d := by
  induction k generalizing h c with
  | zero => exact ⟨0,c,by omega,⟨rfl,rfl⟩,g⟩
  | succ k ih =>
    obtain ⟨n,stop⟩ := restartFinite h pos
    obtain ⟨a,x,t₁,fx⟩ := toFence grow h pos stop g
    obtain ⟨b,y,bp,t₂,ry⟩ := register fx
    obtain ⟨d,z,kd,t₃,rz⟩ := ih (h+1) (by omega) ry
    have eq : h+1+k = h+(k+1) := by omega
    refine ⟨a+b+d,z,by omega,?_,eq ▸ rz⟩
    simpa [List.replicate_succ] using (t₁.comp t₂).comp t₃
end Z2DirectStockConditionalEpoch
#print axioms Z2DirectStockConditionalEpoch.epochs
