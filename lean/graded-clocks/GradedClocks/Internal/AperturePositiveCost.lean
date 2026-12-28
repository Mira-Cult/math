import GradedClocks.Internal.AperturePositiveGuard

/-! Count emitted ANF constructors without generating a term or
normalizing a proof. Not an aperture estimate or runtime bound. -/
namespace Aperture.Bridge.Positive
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots NatFlow Values)
open Counter (Comp Arr)
open Syntax (Proper)
variable {n m : Nat} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}

open Arith (nodes total budget)

theorem joined (u v : E) : nodes (join u v) = nodes u + nodes v + 6 := by
  simp only [join,pairBody,nodes]
  omega

theorem nested (m : Nat) (v : Slots m) (u : E) :
    nodes (nest m v u) = nodes u + 5*m := by
  induction m generalizing u with
  | zero => simp [nest]
  | succ m ih => rw [nest,ih]; simp only [offer,nodes]; omega

theorem grouped (m : Nat) (cs : Fin m → Slots n → E) (w : Slots m)
    (h : ∀ i v, nodes (cs i v) = w i) (v : Slots n) :
    nodes (many m cs v) = 2 + total m (fun i => w i + 6) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [many,joined,h,ih (fun i => cs i.succ) (fun i => w i.succ) (fun i => h i.succ),total]
    omega

def cost : {n : Nat} → PR n → Nat
  | _, .comp (m := m) f ps =>
    cost f + 8 + 5*m + total m (fun i => cost (ps i)+6) + total m (fun i => budget (ps i)+1)
  | _, .recN b f =>
    cost b + cost f + budget (pointer (.recN b f)) +
      budget (.recN b f) + budget b + budget f + 40
  | _, _ => 4

theorem count (p : PR n) (v : Slots n) : nodes ((compile p).term v) = cost p := by
  induction p with
  | zero | succ | proj => rfl
  | @comp n m f ps hf hp =>
    simp only [compile,combine,compBody,cost]
    rw [Arith.fillNodes _ _ _ _ (fun i => budget (ps i)) (fun i => Arith.count (ps i)),
      nested,joined,grouped m _ (fun i => cost (ps i)) hp,hf]
    omega
  | recN b f hb hf =>
    simp only [compile,recursion,recBody,goProof,startProof,stepProof,pairBody,
      nodes,Arith.count,hb,hf,cost]
    omega

theorem emitted (p : PR 2) (c : GraphNegative p) :
    nodes (Counter.discharge p (convert p c)).term =
      nodes c.term + cost p + 2*budget p + 109 := by
  rw [dischargeNodes,count]

end Aperture.Bridge.Positive
