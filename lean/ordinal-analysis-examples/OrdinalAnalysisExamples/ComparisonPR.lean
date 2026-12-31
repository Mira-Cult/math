import OrdinalAnalysisExamples.ComparisonRanks
import ArithmeticCoding.Numeric

/-! Literal numeric PR realizations of the common transition and
limit-label rules. All comparisons concern the original Node/Edge and
Limits.label definitions. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Aperture Bridge Code Aperture.ComputabilityBridge

def rawEdge (h : Hit) (y x : Nat) : Bool :=
  bif x % 3 == 0 then y % 3 == 1
  else bif x % 3 == 1 then
    (y % 3 == 2) && (nodeFirst y == nodeFirst x) && (nodeThird y == 0)
  else
    (y % 3 == 2) && (nodeFirst y == nodeFirst x) &&
      (nodeSecond y == nodeSecond x) && (nodeThird y == nodeThird x+1) &&
      (nodeThird x < work h (nodeFirst x) (nodeSecond x))

theorem firstNode (n : Nat) : nodeFirst (nodeCode (.first n)) = n := by
  have mod : (3*n+1)%3=1 := by omega
  have div : (3*n+1)/3=n := by omega
  simp [nodeFirst,nodeCode,mod,div]

theorem tailNode (n t j : Nat) :
    nodeFirst (nodeCode (.tail n t j)) = n ∧
    nodeSecond (nodeCode (.tail n t j)) = t ∧
    nodeThird (nodeCode (.tail n t j)) = j := by
  have mod : (3*Nat.pair n (Nat.pair t j)+2)%3=2 := by omega
  have div : (3*Nat.pair n (Nat.pair t j)+2)/3=Nat.pair n (Nat.pair t j) := by omega
  simp [nodeFirst,nodeSecond,nodeThird,nodeCode,mod,div]

theorem rootTag : nodeCode .root % 3 = 0 := rfl
theorem firstTag (n : Nat) : nodeCode (.first n) % 3 = 1 := by simp [nodeCode]
theorem tailTag (n t j : Nat) : nodeCode (.tail n t j) % 3 = 2 := by simp [nodeCode]

theorem rawEdgeExact (h : Hit) (x y : Node) :
    rawEdge h (nodeCode y) (nodeCode x) = true ↔ Edge h x y := by
  constructor
  · intro yes
    cases x with
    | root =>
      cases y <;> simp [rawEdge,rootTag,firstTag,tailTag] at yes
      exact .ask _
    | first n =>
      cases y with
      | root => simp [rawEdge,rootTag,firstTag] at yes
      | first m => simp [rawEdge,firstTag] at yes
      | tail m t j =>
        simp [rawEdge,firstTag,tailTag,firstNode,(tailNode m t j).1,(tailNode m t j).2.2] at yes
        obtain ⟨rfl,rfl⟩ := yes
        exact .reply _ _
    | tail n t j =>
      cases y with
      | root => simp [rawEdge,rootTag,tailTag] at yes
      | first m => simp [rawEdge,firstTag,tailTag] at yes
      | tail m u k =>
        simp [rawEdge,tailTag,(tailNode n t j).1,(tailNode n t j).2.1,(tailNode n t j).2.2,
          (tailNode m u k).1,(tailNode m u k).2.1,(tailNode m u k).2.2] at yes
        rcases yes with ⟨⟨⟨rfl,rfl⟩,rfl⟩,more⟩
        exact .tick more
  · intro e
    cases e with
    | ask n => simp [rawEdge,rootTag,firstTag]
    | reply n t =>
      simp [rawEdge,firstTag,tailTag,firstNode,(tailNode n t 0).1,(tailNode n t 0).2.2]
    | @tick n t j more =>
      simp [rawEdge,tailTag,(tailNode n t j).1,(tailNode n t j).2.1,(tailNode n t j).2.2,
        (tailNode n t (j+1)).1,(tailNode n t (j+1)).2.1,(tailNode n t (j+1)).2.2,more]

theorem rawEdgePR {h : Hit} (hp : Primrec₂ h) : Primrec₂ (rawEdge h) := by
  unfold Primrec₂ rawEdge
  let y : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let x : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let xtag := Primrec.nat_mod.comp x (Primrec.const 3)
  let ytag := Primrec.nat_mod.comp y (Primrec.const 3)
  let nEq := Primrec.beq.comp (nodeFirstPR.comp y) (nodeFirstPR.comp x)
  let tEq := Primrec.beq.comp (nodeSecondPR.comp y) (nodeSecondPR.comp x)
  let jEq := Primrec.beq.comp (nodeThirdPR.comp y) (Primrec.succ.comp (nodeThirdPR.comp x))
  let ltP : Primrec₂ (fun a b : Nat => decide (a < b)) := Primrec.nat_lt.decide
  let more := ltP.comp (nodeThirdPR.comp x)
    ((workPR hp).comp (nodeFirstPR.comp x) (nodeSecondPR.comp x))
  let ytail := Primrec.beq.comp ytag (Primrec.const 2)
  exact Primrec.cond (Primrec.beq.comp xtag (Primrec.const 0))
    (Primrec.beq.comp ytag (Primrec.const 1))
    (Primrec.cond (Primrec.beq.comp xtag (Primrec.const 1))
      (Primrec.and.comp (Primrec.and.comp ytail nEq)
        (Primrec.beq.comp (nodeThirdPR.comp y) (Primrec.const 0)))
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.and.comp ytail nEq) tEq) jEq) more))

theorem literalComparisonEdges {h : Hit} (hp : Primrec₂ h) :
    ∃ c : PR 2, ∀ x y, test c (nodeCode y) (nodeCode x) = 1 ↔ Edge h x y := by
  have p : Primrec₂ (fun y x => bif rawEdge h y x then 1 else 0) :=
    Primrec.cond (rawEdgePR hp) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c,hc⟩ := literalPR₂ p
  exact ⟨c,fun x y => by rw [hc]; simp [rawEdgeExact]⟩

def markCode : Mark → Nat
  | .top => 0
  | .pair i j => Nat.pair i j+1

def rawCommonLabel (k : Nat) : Nat :=
  bif k % 3 == 0 then 0 else
  bif k % 3 == 1 then Nat.pair (nodeFirst k+1) 0+1
  else Nat.pair (nodeFirst k) (last (nodeSecond k)-nodeThird k)+1

theorem lastPR : Primrec last := by
  apply Primrec.of_eq (Primrec.nat_rec₁ 1 (show Primrec₂ (fun t a : Nat => a+t+2) from
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst) (Primrec.const 2)))
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [last,← ih]

theorem rawCommonLabelPR : Primrec rawCommonLabel := by
  unfold rawCommonLabel
  let tag := Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  exact Primrec.cond (Primrec.beq.comp tag (Primrec.const 0)) (Primrec.const 0)
    (Primrec.cond (Primrec.beq.comp tag (Primrec.const 1))
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.succ.comp nodeFirstPR) (Primrec.const 0)))
      (Primrec.succ.comp (Primrec₂.natPair.comp nodeFirstPR
        (Primrec.nat_sub.comp (lastPR.comp nodeSecondPR) nodeThirdPR))))

theorem rawCommonLabelExact (x : Node) :
    rawCommonLabel (nodeCode x) = markCode (label x) := by
  cases x with
  | root => rfl
  | first n => simp [rawCommonLabel,firstTag,firstNode,label,markCode]
  | tail n t j => simp [rawCommonLabel,tailTag,(tailNode n t j).1,(tailNode n t j).2.1,
      (tailNode n t j).2.2,label,markCode]

theorem literalCommonLabel : ∃ c : PR 1, ∀ x, unary c (nodeCode x) = markCode (label x) := by
  obtain ⟨c,hc⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr rawCommonLabelPR)
  refine ⟨c,?_⟩
  intro x; rw [unary,hc]
  exact rawCommonLabelExact x

#print axioms literalComparisonEdges
#print axioms literalCommonLabel
end OrdinalProperties.RelativeSearch
