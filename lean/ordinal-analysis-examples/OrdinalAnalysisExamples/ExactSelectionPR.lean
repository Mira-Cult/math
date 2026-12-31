import OrdinalAnalysisExamples.ExactSelectionComputability
import OrdinalAnalysis.ExactCover
import ArithmeticCodingMathlib.PrimrecBridge
import ArithmeticCoding.Numeric

/-! Literal PR admission and branch lengths, and the actual finite rank
calculation of the exact-selection family. The input tag 2 carries
a finite receipt, not an oracle answer. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open OrdinalProperties.Selection OrdinalProperties.Cover
open Aperture Bridge Aperture.ComputabilityBridge Code

def rawAdmit (h : Hit) (q : Nat) : Bool :=
  bif q % 3 == 2 then h (Nat.unpair (q/3)).1 (Nat.unpair (q/3)).2 else true

def rawBranch (h : Hit) (q t : Nat) : Nat :=
  let n := q/3
  bif q % 3 == 0 then 2*n
  else bif q % 3 == 1 then 2*n+1+(bif h n t then 1 else 0)
  else 2*(Nat.unpair n).1+1

theorem rawAdmitExact (h : Hit) (q : Input) :
    rawAdmit h (inputCode q) = admitted h q := by
  cases q with
  | even n => simp [rawAdmit,inputCode,Nat.mul_comm 3,admitted]
  | ask n =>
    have mod : (3*n+1)%3=1 := by omega
    simp [rawAdmit,inputCode,admitted,mod]
  | witness n t =>
    have mod : (3*Nat.pair n t+2)%3=2 := by omega
    have div : (3*Nat.pair n t+2)/3=Nat.pair n t := by omega
    simp [rawAdmit,inputCode,admitted,mod,div]

theorem rawBranchExact (h : Hit) (q : Input) (t : Nat) :
    rawBranch h (inputCode q) t = branch h t q := by
  cases q with
  | even n => simp [rawBranch,inputCode,branch,Nat.mul_comm 3]
  | ask n =>
    have mod : (3*n+1)%3=1 := by omega
    have div : (3*n+1)/3=n := by omega
    simp [rawBranch,inputCode,branch,mod,div]
  | witness n j =>
    have mod : (3*Nat.pair n j+2)%3=2 := by omega
    have div : (3*Nat.pair n j+2)/3=Nat.pair n j := by omega
    simp [rawBranch,inputCode,branch,mod,div]

theorem rawAdmitPR {h : Hit} (hp : Primrec₂ h) : Primrec (rawAdmit h) := by
  unfold rawAdmit
  apply Primrec.cond
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3)) (Primrec.const 2))
  · exact hp.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 3))))
      (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 3))))
  · exact Primrec.const true

theorem rawBranchPR {h : Hit} (hp : Primrec₂ h) : Primrec₂ (rawBranch h) := by
  unfold Primrec₂ rawBranch
  let div := Primrec.nat_div.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat)) (Primrec.const 3)
  let dbl := Primrec.nat_mul.comp (Primrec.const 2) div
  let mod := Primrec.nat_mod.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat)) (Primrec.const 3)
  apply Primrec.cond (Primrec.beq.comp mod (Primrec.const 0)) dbl
  apply Primrec.cond (Primrec.beq.comp mod (Primrec.const 1))
  · exact Primrec.nat_add.comp (Primrec.succ.comp dbl)
      (Primrec.cond (hp.comp div Primrec.snd) (Primrec.const 1) (Primrec.const 0))
  · exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.unpair.comp div)))

theorem rawAdmissionAndBranch {h : Hit} (hp : Primrec₂ h) :
    ∃ admit : PR 1, ∃ length : PR 2,
      (∀ q, unary admit (inputCode q) = (bif admitted h q then 1 else 0)) ∧
      ∀ q t, test length (inputCode q) t = branch h t q := by
  obtain ⟨a,ha⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr
    (Primrec.cond (rawAdmitPR hp) (Primrec.const 1) (Primrec.const 0)))
  obtain ⟨b,hb⟩ := literalPR₂ (rawBranchPR hp)
  refine ⟨a,b,?_,?_⟩
  · intro q
    rw [unary]
    rw [ha]
    change (bif rawAdmit h (inputCode q) then 1 else 0) = (bif admitted h q then 1 else 0)
    rw [rawAdmitExact]
  · intro q t; rw [hb,rawBranchExact]

/-- A finite branch forest of exact length, with a single fan root. A
branch of length zero contributes no edges. -/
inductive FanNode where
  | root
  | stage (reply remaining : Nat)
  deriving DecidableEq

def fanEdge (f : Nat → Nat) : FanNode → FanNode → Prop
  | .stage t k, .root => f t = k+1
  | .stage t k, .stage u j => t=u ∧ j=k+1
  | _, _ => False

def fanLabel (r : Nat) : FanNode → Nat
  | .root => r
  | .stage _ k => k

theorem fanDrops {f : Nat → Nat} {r : Nat} (upper : ∀ t, f t ≤ r)
    {x y : FanNode} (e : fanEdge f x y) :
    fanLabel r x < fanLabel r y := by
  cases x with
  | root => cases y <;> contradiction
  | stage t k =>
    cases y with
    | root =>
      change f t = k+1 at e
      have le := upper t
      change k < r
      omega
    | stage u j =>
      obtain ⟨_,eq⟩ := e
      change k < j
      omega

theorem fanWF {f : Nat → Nat} {r : Nat} (upper : ∀ t, f t ≤ r) :
    WellFounded (fanEdge f) :=
  Subrelation.wf (fun e => fanDrops upper e) (measure (fanLabel r)).wf

theorem fanLocal {f : Nat → Nat} {r : Nat} (attain : ∃ t, f t = r) :
    Local Nat.lt (fanLabel r) (r:=fanEdge f) := by
  intro a b lt
  cases a with
  | root =>
    change b < r at lt
    obtain ⟨t,eq⟩ := attain
    refine ⟨.stage t (r-1), ?_, ?_⟩
    · simp [fanEdge]; omega
    · simp [BelowOrEqual,fanLabel]; omega
  | stage t j =>
    change b < j at lt
    refine ⟨.stage t (j-1),?_,?_⟩
    · simp [fanEdge]; omega
    · simp [BelowOrEqual,fanLabel]; omega

theorem exactFan {h : Hit} {q : Input} {r : Nat} (hr : Realizes h q r) :
    Exact Nat.lt Nat.lt_wfRel.wf (fanLabel r) (r:=fanEdge (fun t => branch h t q))
      (wr:=fanWF hr.2.1) :=
  (exactIffLocal Nat.lt Nat.lt_wfRel.wf Nat.lt_trans
    (fun a b => Nat.lt_trichotomy a b |>.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
    (fanLabel r) (fanDrops hr.2.1)).mpr (fanLocal hr.2.2)

def fanCode : FanNode → Nat
  | .root => 0
  | .stage t k => Nat.pair t k+1

def fanDecode (n : Nat) : FanNode :=
  if n = 0 then .root else .stage (Nat.unpair (n-1)).1 (Nat.unpair (n-1)).2

theorem fanCodec (x : FanNode) : fanDecode (fanCode x) = x := by
  cases x <;> simp [fanCode,fanDecode]

def rawFanEdge (h : Hit) (q y x : Nat) : Bool :=
  bif y == 0 then false else
  bif x == 0 then
    rawBranch h q (Nat.unpair (y-1)).1 == (Nat.unpair (y-1)).2+1
  else ((Nat.unpair (y-1)).1 == (Nat.unpair (x-1)).1) &&
    ((Nat.unpair (x-1)).2 == (Nat.unpair (y-1)).2+1)

theorem rawFanEdgeExact (h : Hit) (q : Input) (x y : FanNode) :
    rawFanEdge h (inputCode q) (fanCode y) (fanCode x) = true ↔
      fanEdge (fun t => branch h t q) y x := by
  cases x <;> cases y <;> simp [rawFanEdge,fanCode,fanEdge,rawBranchExact]

theorem rawFanEdgePR {h : Hit} (hp : Primrec₂ h) (q : Nat) :
    Primrec₂ (rawFanEdge h q) := by
  unfold Primrec₂ rawFanEdge
  let y : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let x : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let py := Primrec.unpair.comp (Primrec.pred.comp y)
  let px := Primrec.unpair.comp (Primrec.pred.comp x)
  let yt := Primrec.fst.comp py
  let yk := Primrec.snd.comp py
  let xt := Primrec.fst.comp px
  let xk := Primrec.snd.comp px
  exact Primrec.cond (Primrec.beq.comp y (Primrec.const 0)) (Primrec.const false)
    (Primrec.cond (Primrec.beq.comp x (Primrec.const 0))
      (Primrec.beq.comp ((rawBranchPR hp).comp (Primrec.const q) yt) (Primrec.succ.comp yk))
      (Primrec.and.comp (Primrec.beq.comp yt xt) (Primrec.beq.comp xk (Primrec.succ.comp yk))))

theorem uniformFanEdgePR {h : Hit} (hp : Primrec₂ h) :
    Primrec (fun p : Nat × Nat × Nat => rawFanEdge h p.1 p.2.1 p.2.2) := by
  unfold rawFanEdge
  let q : Primrec (Prod.fst : Nat × Nat × Nat → Nat) := Primrec.fst
  let y := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × Nat → Nat × Nat))
  let x := Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × Nat → Nat × Nat))
  let py := Primrec.unpair.comp (Primrec.pred.comp y)
  let px := Primrec.unpair.comp (Primrec.pred.comp x)
  let yt := Primrec.fst.comp py
  let yk := Primrec.snd.comp py
  let xt := Primrec.fst.comp px
  let xk := Primrec.snd.comp px
  exact Primrec.cond (Primrec.beq.comp y (Primrec.const 0)) (Primrec.const false)
    (Primrec.cond (Primrec.beq.comp x (Primrec.const 0))
      (Primrec.beq.comp ((rawBranchPR hp).comp q yt) (Primrec.succ.comp yk))
      (Primrec.and.comp (Primrec.beq.comp yt xt) (Primrec.beq.comp xk (Primrec.succ.comp yk))))

theorem uniformLiteralFanChecker {h : Hit} (hp : Primrec₂ h) :
    ∃ check : PR 3, ∀ q x y,
      check.eval (cons (inputCode q) (cons (fanCode y) (cons (fanCode x) Fin.elim0))) = 1 ↔
      fanEdge (fun t => branch h t q) y x := by
  have pf : Primrec (fun v : List.Vector Nat 3 => bif rawFanEdge h v.head v.tail.head v.tail.tail.head then 1 else 0) :=
    Primrec.cond ((uniformFanEdgePR hp).comp
      (Primrec.vector_head.pair ((Primrec.vector_head.comp Primrec.vector_tail).pair
      (Primrec.vector_head.comp (Primrec.vector_tail.comp Primrec.vector_tail)))))
      (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c,hc⟩ := literalPR (Nat.Primrec'.prim_iff.mpr pf)
  refine ⟨c,?_⟩
  intro q x y
  rw [hc]
  change (bif rawFanEdge h (inputCode q) (fanCode y) (fanCode x) then 1 else 0) = 1 ↔ _
  simp [rawFanEdgeExact]

theorem literalFanChecker {h : Hit} (hp : Primrec₂ h) (q : Input) :
    ∃ check : PR 2, ∀ x y,
      test check (fanCode y) (fanCode x) = 1 ↔ fanEdge (fun t => branch h t q) y x := by
  have pr : Primrec₂ (fun y x => bif rawFanEdge h (inputCode q) y x then 1 else 0) :=
    Primrec.cond (rawFanEdgePR hp (inputCode q)) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c,hc⟩ := literalPR₂ pr
  exact ⟨c,fun x y => by rw [hc]; simp [rawFanEdgeExact]⟩

#print axioms uniformLiteralFanChecker
#print axioms literalFanChecker
#print axioms rawAdmissionAndBranch
#print axioms exactFan
end OrdinalProperties.RelativeSearch
