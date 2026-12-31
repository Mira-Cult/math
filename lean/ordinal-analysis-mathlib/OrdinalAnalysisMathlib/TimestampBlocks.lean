import OrdinalAnalysisMathlib.RelativeComputability
import OrdinalAnalysisMathlib.EffectiveOptimality

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.TimestampBlocks
open OrdinalAnalysisMathlib.RelativeComputability OrdinalAnalysisMathlib.EffectiveRanks
open Ordinal Primrec

variable {O : Set (Nat →. Nat)}

def prefixSum (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem prefixSum_computable {f : Nat→Nat} (hf : ComputableIn O f) :
    ComputableIn O (prefixSum f) := by
  let step : Nat→Nat := fun p => p.unpair.2.unpair.2 + f p.unpair.2.unpair.1
  have hi : Primrec (fun p : Nat => p.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hj : Primrec (fun p : Nat => p.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hs : ComputableIn O step :=
    prim_comp₂ Primrec.nat_add hj.computableIn (comp hf hi.computableIn)
  have K := Nat.RecursiveIn.prec (O:=O) Nat.RecursiveIn.zero (nat_code hs)
  have exactK : ∀ p, (let (a,n) := Nat.unpair p
      n.rec (0 : Part Nat) fun y IH => do
        let i ← IH
        Part.some (step (Nat.pair a (Nat.pair y i)))) = Part.some (prefixSum f p.unpair.2) := by
    have aux (a n : Nat) : (n.rec (0 : Part Nat) fun y IH => do
        let i ← IH
        Part.some (step (Nat.pair a (Nat.pair y i)))) = Part.some (prefixSum f n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (Nat.rec (motive := fun _ => Part Nat) (0 : Part Nat) (fun y IH => IH.bind fun i =>
          Part.some (step (Nat.pair a (Nat.pair y i)))) n).bind _ = _
        change Nat.rec (motive := fun _ => Part Nat) (0 : Part Nat) (fun y IH => IH.bind fun i =>
          Part.some (step (Nat.pair a (Nat.pair y i)))) n = _ at ih
        rw [ih]
        simp [step,Nat.unpair_pair,prefixSum]
    intro p
    exact aux _ _
  have HK := Nat.RecursiveIn.of_eq K exactK
  have hp : Nat.RecursiveIn O (fun n => Part.some (Nat.pair 0 n)) :=
    Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair Nat.RecursiveIn.zero
      (nat_code (Primrec.id.computableIn : ComputableIn O (id : Nat→Nat)))) (by intro n; change (Part.map Nat.pair (Part.some 0) <*> Part.some n) = _; apply Part.ext; simp [Seq.seq,Part.bind,Part.assert,Part.mem_some_iff,eq_comm])
  exact from_nat_code (Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp HK hp) (by simp [Nat.unpair_pair]))

/-- A timestamp schedule with unique positive entry stages; stage zero is
reserved for absence. The entry test is independently primitive recursive. -/
structure Schedule where
  hit : Nat→Nat→Bool
  test : Primrec₂ hit
  positive : ∀ k t, hit k t=true → 0<t
  unique : ∀ k t u, hit k t=true → hit k u=true → t=u

def Schedule.member (H : Schedule) (k : Nat) : Prop := ∃ t, H.hit k t=true

noncomputable def Schedule.stage (H : Schedule) (k : Nat) : Nat := by
  classical
  exact if h : H.member k then Nat.find h else 0

theorem Schedule.stage_hit (H : Schedule) {k : Nat} (h : H.member k) :
    H.hit k (H.stage k)=true := by
  classical
  simp [Schedule.stage,h,Nat.find_spec h]

theorem Schedule.stage_unique (H : Schedule) {k t : Nat} (h : H.hit k t=true) :
    H.stage k=t := H.unique _ _ _ (H.stage_hit ⟨t,h⟩) h

theorem Schedule.stage_computable (H : Schedule) (c : Nat→Bool)
    (hc : ComputableIn O c) (correct : ∀ k, c k=true ↔ H.member k) :
    ComputableIn O H.stage := by
  let p : Nat→Nat→Bool := fun k t => if c k then H.hit k t else t==0
  have hp : ComputableIn₂ O p := by
    have hpF : Primrec (fun a : Bool × (Bool × Nat) => if a.1 then a.2.1 else a.2.2==0) :=
      Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.fst.comp Primrec.snd)
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).decide
    exact comp hpF.computableIn (pair (comp hc Primrec.fst.computableIn)
      (pair H.test.computableIn₂ Primrec.snd.computableIn))
  have total : ∀ k, ∃ t, p k t=true := by
    intro k
    by_cases h : c k=true
    · obtain ⟨t,ht⟩ := (correct k).mp h
      exact ⟨t,by simp [p,h,ht]⟩
    · exact ⟨0,by simp [p,h]⟩
  have eq : leastWitness p total = H.stage := by
    funext k
    have h : p k (leastWitness p total k)=true := Nat.find_spec (total k)
    by_cases m : c k=true
    · exact (H.stage_unique (by simpa [p,m] using h)).symm
    · have hn : ¬H.member k := fun v => m ((correct k).mpr v)
      have e : leastWitness p total k=0 := by simpa [p,m] using h
      simpa [Schedule.stage,hn] using e
  exact eq ▸ leastWitness_computable total hp

/-- Exact comparison-presentation facts supplied by the timestamp-block
coding: endpoint at or after the entry stage and all points of block k
before the prefix sum of its block lengths. -/
structure BlockProfile (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (order : Ordinal.type r=Ordinal.omega0+1) (H : Schedule) where
  block : Nat→Nat
  endpoint : Nat→Nat
  blockPR : Primrec block
  endpointPR : Primrec endpoint
  endpointNonTop : ∀ k, endpoint k≠omegaTop r order
  endpointStage : ∀ k, H.stage k ≤ omegaPosition r order (endpoint k)
  positionBound : ∀ x, x≠omegaTop r order →
    omegaPosition r order x < prefixSum (fun i=>max i (H.stage i)+2) (block x+1)

theorem bound_from_member {r : Nat→Nat→Prop} [IsWellOrder Nat r]
    {order : Ordinal.type r=Ordinal.omega0+1} {H : Schedule}
    (D : BlockProfile r order H) (c : Nat→Bool) (hc : ComputableIn O c)
    (correct : ∀ k, c k=true ↔ H.member k) :
    ∃ b : Nat→Nat, ComputableIn O b ∧ ∀ x, x≠omegaTop r order → omegaPosition r order x≤b x := by
  let size : Nat→Nat := fun i=>max i (H.stage i)+2
  have hs : ComputableIn O size := by
    have hmax : Primrec₂ (max : Nat→Nat→Nat) := Primrec.nat_max
    exact prim_comp₂ Primrec.nat_add (prim_comp₂ hmax Primrec.id.computableIn (H.stage_computable c hc correct))
      (Primrec.const 2).computableIn
  refine ⟨fun x=>prefixSum size (D.block x+1),?_,?_⟩
  · exact RelativeComputability.comp (f := prefixSum size) (g := fun x => D.block x+1) (prefixSum_computable hs) (Primrec.succ.comp D.blockPR).computableIn
  · exact fun x hx => (D.positionBound x hx).le

def Schedule.through (H : Schedule) (k b : Nat) : Bool :=
  (List.range (b+1)).any (H.hit k)

theorem Schedule.through_correct (H : Schedule) (k b : Nat) :
    H.through k b=true ↔ ∃ t≤b, H.hit k t=true := by
  simp [Schedule.through,List.any_eq_true]

theorem Schedule.throughPR (H : Schedule) : Primrec₂ H.through := by
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (H.test.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem member_from_bound {r : Nat→Nat→Prop} [IsWellOrder Nat r]
    {order : Ordinal.type r=Ordinal.omega0+1} {H : Schedule}
    (D : BlockProfile r order H)
    (b : Nat→Nat) (hb : ComputableIn O b)
    (bound : ∀ x, x≠omegaTop r order → omegaPosition r order x≤b x) :
    ∃ c : Nat→Bool, ComputableIn O c ∧ ∀ k, c k=true ↔ H.member k := by
  refine ⟨fun k=>H.through k (b (D.endpoint k)),
    comp H.throughPR.computableIn₂ (pair Primrec.id.computableIn (comp hb D.endpointPR.computableIn)),?_⟩
  intro k
  rw [H.through_correct]
  constructor
  · rintro ⟨t,_,ht⟩
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨t,?_,ht⟩
    rw [←H.stage_unique ht]
    exact (D.endpointStage k).trans (bound _ (D.endpointNonTop k))

theorem timestampBoundIff {r : Nat→Nat→Prop} [IsWellOrder Nat r]
    {order : Ordinal.type r=Ordinal.omega0+1} {H : Schedule}
    (D : BlockProfile r order H) :
    (∃ c : Nat→Bool, ComputableIn O c ∧ ∀ k, c k=true ↔ H.member k) ↔
    (∃ b : Nat→Nat, ComputableIn O b ∧ ∀ x, x≠omegaTop r order → omegaPosition r order x≤b x) := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact bound_from_member D c hc h
  · rintro ⟨b,hb,h⟩
    exact member_from_bound D b hb h

#print axioms timestampBoundIff
end OrdinalAnalysisMathlib.TimestampBlocks
