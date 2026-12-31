import OrdinalAnalysisExamples.ExactSelectionComputability
import OrdinalAnalysisExamples.Limits
import OrdinalAnalysis.ExactCover

/-! The oracle-degree reductions for the two-query tree example.
The numeric node encoding is deliberately independent of the labels. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch

def nodeCode : Node → Nat
  | .root => 0
  | .first n => 3*n+1
  | .tail n t j => 3*Nat.pair n (Nat.pair t j)+2

def nodeDecode (k : Nat) : Node :=
  if k % 3 = 1 then .first (k/3)
  else if k % 3 = 2 then
    let (n,r) := Nat.unpair (k/3)
    let (t,j) := Nat.unpair r
    .tail n t j
  else .root

@[simp] theorem nodeRoundTrip (s : Node) : nodeDecode (nodeCode s) = s := by
  cases s with
  | root => rfl
  | first n =>
    have mod : (3*n+1)%3=1 := by omega
    have div : (3*n+1)/3=n := by omega
    simp [nodeDecode,nodeCode,mod,div]
  | tail n t j =>
    have mod : (3*Nat.pair n (Nat.pair t j)+2)%3=2 := by omega
    have div : (3*Nat.pair n (Nat.pair t j)+2)/3=Nat.pair n (Nat.pair t j) := by omega
    simp [nodeDecode,nodeCode,mod,div]

def effectiveComparison (O : Oracle) (h g : Hit) : Prop :=
  ∃ f : Comparison h g, TotalIn O (fun k => nodeCode (f.send (nodeDecode k)))

def effectiveLabelling (O : Oracle) (h : Hit) : Prop :=
  ∃ f : Labelling h, TotalIn O (fun k => f.label (nodeDecode k))

theorem occurredPrim {h : Hit} (hp : Primrec₂ h) : Primrec₂ (occurred h) := by
  apply Primrec₂.of_eq (Primrec.nat_rec (hp.comp Primrec.id (Primrec.const 0))
    (show Primrec₂ (fun n (j : Nat × Bool) => j.2 || h n (j.1+1)) from
      Primrec.or.comp (Primrec.snd.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))))
  intro n t
  induction t with
  | zero => rfl
  | succ t ih => simp [occurred,← ih]

theorem boundDecidesEffective {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (b : Bound h) (bc : TotalIn O b.value) :
    Decides O (fun n => ∃ t, h n t = true) := by
  let f := fun n t => bif occurred h n t then 1 else 0
  have fPR : Primrec₂ f := Primrec.cond (occurredPrim hp) (Primrec.const 1) (Primrec.const 0)
  refine ⟨fun n => f n (b.value n),binary fPR (prim Primrec.id) bc,?_⟩
  intro n
  simp [f,b.decides n]

theorem comparisonLower {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (eff : effectiveComparison O h empty) :
    Decides O (fun n => ∃ t, h n t = true) := by
  obtain ⟨f,fc⟩ := eff
  have firstPR : Primrec (fun n => 3*n+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 1)
  have decodePR : Primrec (fun n : Nat => n/3) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 3)
  apply boundDecidesEffective hp f.bound
  apply Nat.RecursiveIn.of_eq (comp (prim decodePR) (comp fc (prim firstPR)))
  intro n
  change Part.some (nodeCode (f.send (nodeDecode (3*n+1))) /3) = _
  rw [show nodeDecode (3*n+1) = Node.first n from nodeRoundTrip (.first n),f.chosen]
  simp [nodeCode,Nat.mul_comm 3]
  omega

theorem labellingLower {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (eff : effectiveLabelling O h) :
    Decides O (fun n => ∃ t, h n t = true) := by
  obtain ⟨f,fc⟩ := eff
  have firstPR : Primrec (fun n => 3*n+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 1)
  apply boundDecidesEffective hp f.bound
  apply Nat.RecursiveIn.of_eq (comp (prim Primrec.pred) (comp fc (prim firstPR)))
  intro n
  change Part.some ((f.label (nodeDecode (3*n+1))).pred) = _
  rw [show nodeDecode (3*n+1) = Node.first n from nodeRoundTrip (.first n)]
  rfl

def nodeFirst (k : Nat) : Nat :=
  bif k % 3 == 1 then k/3 else (Nat.unpair (k/3)).1

def nodeSecond (k : Nat) : Nat := (Nat.unpair (Nat.unpair (k/3)).2).1
def nodeThird (k : Nat) : Nat := (Nat.unpair (Nat.unpair (k/3)).2).2

theorem nodeFirstPR : Primrec nodeFirst := by
  unfold nodeFirst
  let div := Primrec.nat_div.comp Primrec.id (Primrec.const 3)
  exact Primrec.cond
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3)) (Primrec.const 1))
    div (Primrec.fst.comp (Primrec.unpair.comp div))

theorem nodeSecondPR : Primrec nodeSecond :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 3)))))

theorem nodeThirdPR : Primrec nodeThird :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 3)))))

theorem comparisonFromBound {O : Oracle} {h : Hit} (b : Bound h) (bc : TotalIn O b.value) :
    effectiveComparison O h empty := by
  let render := fun k bval : Nat =>
    bif k % 3 == 1 then 3*bval+1 else
      bif k % 3 == 2 then 3*Nat.pair bval (Nat.pair bval (nodeThird k))+2 else 0
  have rp : Primrec₂ render := by
    unfold Primrec₂ render
    let tag := Primrec.nat_mod.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat))
      (Primrec.const 3)
    apply Primrec.cond (Primrec.beq.comp tag (Primrec.const 1))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd))
    exact Primrec.cond (Primrec.beq.comp tag (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec₂.natPair.comp Primrec.snd (Primrec₂.natPair.comp Primrec.snd
          (nodeThirdPR.comp Primrec.fst)))) (Primrec.const 2)) (Primrec.const 0)
  refine ⟨b.comparison,?_⟩
  apply Nat.RecursiveIn.of_eq (binary rp (prim Primrec.id) (comp bc (prim nodeFirstPR)))
  intro k
  change Part.some (render k (b.value (nodeFirst k))) =
    Part.some (nodeCode (b.comparison.send (nodeDecode k)))
  congr 1
  unfold render nodeDecode nodeFirst nodeThird
  by_cases e1 : k % 3 = 1
  · simp [e1,Bound.comparison,nodeCode]
  · by_cases e2 : k % 3 = 2
    · simp [e2,Bound.comparison,nodeCode]
    · simp [e1,e2,Bound.comparison,nodeCode]

theorem workPR {h : Hit} (hp : Primrec₂ h) : Primrec₂ (work h) := by
  have boolWork : Primrec₂ (fun n t : Nat => bif t == n || h n t then t else 0) :=
    Primrec.cond (Primrec.or.comp (Primrec.beq.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat → Nat)) Primrec.fst)
      (show Primrec (fun p : Nat × Nat => h p.1 p.2) from hp))
      Primrec.snd (Primrec.const 0)
  apply Primrec₂.of_eq boolWork
  intro n t
  by_cases e : t=n <;> cases s : h n t <;> simp [work,e,s]

theorem labelFromBoundComputable {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (b : Bound h) (bc : TotalIn O b.value) : TotalIn O (fun k => b.labelling.label (nodeDecode k)) := by
  let render := fun k bval : Nat =>
    bif k % 3 == 1 then bval+1 else
      bif k % 3 == 2 then work h (nodeFirst k) (nodeSecond k) - nodeThird k else 0
  have wp := workPR hp
  have rp : Primrec₂ render := by
    unfold Primrec₂ render
    let tag := Primrec.nat_mod.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat))
      (Primrec.const 3)
    apply Primrec.cond (Primrec.beq.comp tag (Primrec.const 1)) (Primrec.succ.comp Primrec.snd)
    exact Primrec.cond (Primrec.beq.comp tag (Primrec.const 2))
      (Primrec.nat_sub.comp
        (wp.comp (nodeFirstPR.comp Primrec.fst) (nodeSecondPR.comp Primrec.fst))
        (nodeThirdPR.comp Primrec.fst)) (Primrec.const 0)
  apply Nat.RecursiveIn.of_eq (binary rp (prim Primrec.id) (comp bc (prim nodeFirstPR)))
  intro k
  change Part.some (render k (b.value (nodeFirst k))) =
    Part.some (b.labelling.label (nodeDecode k))
  congr 1
  unfold render nodeDecode nodeFirst nodeSecond nodeThird
  by_cases e1 : k % 3 = 1
  · simp [e1,Bound.labelling]
  · by_cases e2 : k % 3 = 2
    · simp [e2,Bound.labelling]
    · simp [e1,e2,Bound.labelling]

theorem labelFromBound {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (b : Bound h) (bc : TotalIn O b.value) : effectiveLabelling O h :=
  ⟨b.labelling,labelFromBoundComputable hp b bc⟩

theorem comparisonAndLabelsDegree {C : Nat → Prop} (re : REPred C) :
    ∃ h : Hit, Primrec₂ h ∧ (∀ n, C n ↔ ∃ t, h n t = true) ∧
      ∀ O : Oracle, (effectiveComparison O h empty ↔ Decides O C) ∧
        (effectiveLabelling O h ↔ Decides O C) := by
  obtain ⟨h,hp,iff,unique,_⟩ := enumerableFirstHit re
  refine ⟨h,hp,iff,fun O => ⟨?_,?_⟩⟩
  · constructor
    · intro f
      obtain ⟨d,hd,ok⟩ := comparisonLower hp f
      exact ⟨d,hd,fun n => (ok n).trans (iff n).symm⟩
    · rintro ⟨d,hd,ok⟩
      obtain ⟨w,wc⟩ := timesOfDecision hp unique (O:=O) ⟨d,hd,fun n => (ok n).trans (iff n)⟩
      exact comparisonFromBound w.bound (binary Primrec.nat_max (prim Primrec.id) wc)
  · constructor
    · intro f
      obtain ⟨d,hd,ok⟩ := labellingLower hp f
      exact ⟨d,hd,fun n => (ok n).trans (iff n).symm⟩
    · rintro ⟨d,hd,ok⟩
      obtain ⟨w,wc⟩ := timesOfDecision hp unique (O:=O) ⟨d,hd,fun n => (ok n).trans (iff n)⟩
      exact labelFromBound hp w.bound (binary Primrec.nat_max (prim Primrec.id) wc)

#print axioms comparisonAndLabelsDegree
#print axioms comparisonLower
#print axioms labellingLower
end OrdinalProperties.RelativeSearch
