import FiniteOrderAnalysis.MasterGradePositions
import NativeCertificateSearch

/-! Effective rank names: a numerical block and the fixed-width
history orders, in width order. Names use the existing primitive
recursive natural pairing; this is equivalent to the even/odd
presentation in the paper. Only the finite prefix below a name is
certified in its own source theory. -/
namespace NativeQuery.GradeRankSelector
open FiniteOrderAnalysis Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Descent Aperture.Tree
open Aperture.Levels Aperture.Levels.Zero
open FiniteOrderAnalysis.TaggedPresentations FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.MasterGradePositions
open Z3Source Aperture.Formula
noncomputable section

def natOrder : Order :=
  ⟨(·<·),inferInstance,fun _ => Nat.lt_irrefl _,Nat.lt_trans,
    fun x y => by rcases Nat.lt_trichotomy x y with h|h|h
                  exact .inr (.inl h); exact .inl h; exact .inr (.inr h),
    Nat.lt_wfRel.wf⟩

def block (g : Nat) : Nat → Order
  | 0 => natOrder
  | d+1 => Graded.Code.historyOrder g d

def nameLt (g y x : Nat) : Prop :=
  (decode y).1 < (decode x).1 ∨
  (decode y).1 = (decode x).1 ∧ (block g (decode x).1).lt (decode y).2 (decode x).2

theorem nameWF (g : Nat) : WellFounded (nameLt g) := by
  constructor
  intro x
  suffices ∀ i n, Acc (nameLt g) (encode i n) from encoded x ▸ this _ _
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro n
    induction n using (block g i).wf.induction with
    | h n hn =>
      constructor
      intro y hy
      unfold nameLt at hy
      rw [decoded] at hy
      rcases hy with h|⟨h,e⟩
      · exact encoded y ▸ ih (decode y).1 h (decode y).2
      · have u := hn (decode y).2 e
        change (decode y).1 = i at h
        rw [← h] at u
        exact encoded y ▸ u

def nameOrder (g : Nat) : Order where
  lt := nameLt g
  test y x := inferInstanceAs (Decidable (_ ∨ _ ∧ _))
  irrefl x h := by
    rcases h with h|⟨_,h⟩
    · omega
    · exact (block g _).irrefl _ h
  trans := by
    intro x y z u v
    rcases u with u|⟨u,e⟩ <;> rcases v with v|⟨v,f⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨u.trans v,(block g _).trans (by rw [←v]; exact e) f⟩
  total y x := by
    rcases Nat.lt_trichotomy (decode y).1 (decode x).1 with h|h|h
    · exact .inr (.inl (.inl h))
    · rcases (block g (decode x).1).total (decode y).2 (decode x).2 with e|e|e
      · left; rw [←encoded y,←encoded x,h,e]
      · exact .inr (.inl (.inr ⟨h,e⟩))
      · exact .inr (.inr (.inr ⟨h.symm,by rw [h]; exact e⟩))
    · exact .inr (.inr (.inl h))
  wf := nameWF g

def fixedRows (g d : Nat) : List (Nat×Present (g+2)) :=
  (List.finRange (d+1)).map fun i => (i.val+1,fixedPresent g i.val (g+2) (by omega))

def finPresent (g d : Nat) : Present (g+2) :=
  taggedPresent (by omega) (numericPresent (g+2) (by omega)) (fixedRows g d)

theorem pickZeroFixed (g d : Nat) :
    TaggedPresentations.pick (numericPresent (g+2) (by omega)) (fixedRows g d) 0 =
      numericPresent (g+2) (by omega) := by
  have h (q) (hq : q∈fixedRows g d) : q.1≠0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    simp
  generalize fixedRows g d = ps at *
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    simp only [TaggedPresentations.pick,ite_eq_right (Ne.symm (h q (by simp)))]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem pickFixed (g d j : Nat) (hj : j≤d) :
    TaggedPresentations.pick (numericPresent (g+2) (by omega)) (fixedRows g d) (j+1) =
      fixedPresent g j (g+2) (by omega) := by
  apply pickUnique
  · apply List.mem_map.mpr
    exact ⟨⟨j,by omega⟩,by simp,rfl⟩
  · intro q hq e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    have he : i.val=j := by omega
    rw [he]

theorem finComparison (g d y x : Nat) (hx : (decode x).1 ≤ d+1) :
    (order (finPresent g d)).lt y x ↔ (nameOrder g).lt y x := by
  change test (code _ _) y x=1 ↔ nameLt g y x
  rw [codeOne,nameLt]
  by_cases e : (decode x).1=0
  · rw [e,pickZeroFixed,show block g 0=natOrder from rfl]
    exact or_congr Iff.rfl (and_congr Iff.rfl (numericOne _ _ _))
  · obtain ⟨j,hj⟩ : ∃ j, (decode x).1=j+1 := ⟨(decode x).1-1,by omega⟩
    rw [hj,pickFixed _ _ _ (by omega),show block g (j+1)=Graded.Code.historyOrder g j from rfl]
    exact or_congr Iff.rfl (and_congr Iff.rfl (fixedOne _ _ _ _ _ _))

theorem lowerNames (g : Nat) : level (g+2) true ≼ descent (nameOrder g) := by
  apply (history (k:=g+2) (by omega) true _).mpr
  intro d
  let f := encode (d+1)
  have b := rootBound (Graded.Code.historyOrder g d)
  have hm : ∀ x y, (Graded.Code.historyOrder g d).lt x y → (nameOrder g).lt (f x) (f y) := by
    intro x y h
    change nameLt g (encode (d+1) x) (encode (d+1) y)
    exact .inr (by simp only [decoded,block]; exact ⟨True.intro,h⟩)
  have b' := mapBounded (C:=whole) f (fun _ => True) (fun _ _ => trivial)
    (fun h _ => hm _ _ h) _ b (fun _ _ => trivial) (fun _ _ => trivial)
  exact compareRanks _ b' (rootCovers _)

theorem upperNames (g : Nat) : descent (nameOrder g) ≼ level (g+2) true := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,_,hx⟩ := upperSegment (nameOrder g) (rootBound _) h
  let d := (decode x).1
  have b := mapBounded (E:=nameOrder g) (F:=order (finPresent g d)) id
    (fun x => (decode x).1≤d+1)
    (fun {x y} h h' => by
      change nameLt g x y at h
      rcases h with h|⟨h,_⟩ <;> omega)
    (fun {x y} h h' => (finComparison g d _ _ h').mpr h)
    (position (nameOrder g) x) (positionSpec _ _).1
    (fun y h => by change nameLt g y x at h; rcases h with h|⟨h,_⟩ <;> omega)
    (C:=whole) (fun _ _ => trivial)
  exact proper (by omega) (finPresent g d) true (Tree.trans hx (compareRanks _ b (rootCovers _)))

theorem exactNames (g : Nat) : Same (descent (nameOrder g)) (level (g+2) true) :=
  ⟨upperNames g,lowerNames g⟩

open Aperture.Code (E unary left right pair ltIf eqIf chooseZero constant pred one two compareWords)

/-- Computable finite prefix code: the corresponding accepted proof
is extracted from the independent same-sort closure theorem, not
embedded in the code. -/
def prefixCode (g d : Nat) : PR 2 :=
  taggedSum Aperture.Code.first Aperture.Code.second
    (paddedCut (Graded.Code.program 0 0) .zero)
    ((List.finRange (d+1)).map fun j => (j.val+1,Graded.Code.program g j.val))

theorem prefixCodeEq (g d : Nat) : (finPresent g d).code = prefixCode g d := by
  unfold finPresent taggedPresent code prefixCode entries fixedRows
  simp only [List.map_map]
  rfl

def cutSelect (g a : Nat) : PR 1 :=
  chooseZero (Aperture.Code.first) .zero
    (eqIf (two (prefixCode g ((decode a).1-1)) (.proj 0) (constant a)) (constant 1) (constant 1) .zero)

theorem cutSelectExact (g a x : Nat) :
    unary (cutSelect g a) x ≠ 0 ↔ (decode x).1 ≠ 0 ∧ (nameOrder g).lt x a := by
  unfold cutSelect
  rw [Aperture.Code.zeroEq,Aperture.Code.runFirst,Aperture.Code.ifEq,Aperture.Code.applyTwo]
  simp only [Aperture.Code.constEq,Aperture.Code.varEq]
  rw [←prefixCodeEq]
  have h : test (finPresent g ((decode a).1-1)).code x a = 1 ↔ (nameOrder g).lt x a :=
    finComparison _ _ _ _ (by omega)
  by_cases e : (decode x).1=0 <;>
    by_cases h' : (nameOrder g).lt x a <;> simp [e,h,h',Aperture.Code.unary,PR.eval]

def nameCutCode (g a : Nat) : PR 2 :=
  paddedCut (prefixCode g ((decode a).1-1)) (cutSelect g a)

def nameCutPresent (g a : Nat) : Present (g+2) :=
  cutPresent (by omega) (finPresent g ((decode a).1-1)) (cutSelect g a)

theorem nameCutCodeEq (g a : Nat) : (nameCutPresent g a).code = nameCutCode g a := by
  change paddedCut (finPresent g ((decode a).1-1)).code (cutSelect g a) =
    paddedCut (prefixCode g ((decode a).1-1)) (cutSelect g a)
  rw [prefixCodeEq]

theorem nameCutStock (g a : Nat) :
    ∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[WO (formula (nameCutCode g a))]⟩ := by
  let i := nameCutPresent g a
  exact ⟨i.proof,by rw [←nameCutCodeEq]; exact i.checked⟩

/-- The proof certificate is found by executable search before
compilation; no proof predicate is evaluated by the resulting reader. -/
def selectProof (g a : Nat) : Aperture.Tier.Source.Target.Input (g+2) :=
  NativeCertificateSearch.search (g+2) (nameCutCode g a) (nameCutStock g a)

def selectInfinite (g a : Nat) := NativeChronologicalOracle.proofReader (selectProof g a)

theorem selectProofCode (g a : Nat) : (selectProof g a).code = nameCutCode g a := rfl

def cutForward (g a x : Nat) : Nat :=
  if unary (cutSelect g a) x=0 then encode 0 x else x

theorem selectedTag (g a x : Nat) (ha : unary (cutSelect g a) x≠0) :
    (decode x).1 ≤ (decode a).1 := by
  have h := ((cutSelectExact _ _ _).mp ha).2
  change nameLt g x a at h
  rcases h with h|⟨h,_⟩ <;> omega

theorem cutComparison (g a x y : Nat) :
    (order (nameCutPresent g a)).lt y x ↔
      (unary (cutSelect g a) y=0 ∧ (unary (cutSelect g a) x≠0 ∨ y<x)) ∨
      (unary (cutSelect g a) y≠0 ∧ unary (cutSelect g a) x≠0 ∧
        (nameOrder g).lt y x) := by
  change test (paddedCut (finPresent g ((decode a).1-1)).code _) y x=1 ↔ _
  rw [paddedCutOne]
  constructor
  · rintro (h|⟨hy,hx,h⟩)
    · exact .inl h
    · exact .inr ⟨hy,hx,(finComparison g _ y x (by have := selectedTag g a x hx; omega)).mp h⟩
  · rintro (h|⟨hy,hx,h⟩)
    · exact .inl h
    · exact .inr ⟨hy,hx,(finComparison g _ y x (by have := selectedTag g a x hx; omega)).mpr h⟩

theorem cutForwardBelow {g a x} (ha : (decode a).1≠0) :
    (nameOrder g).lt (cutForward g a x) a := by
  unfold cutForward
  split
  · apply Or.inl
    rw [decoded]
    omega
  · exact ((cutSelectExact _ _ _).mp ‹_›).2

theorem cutForwardMono (g a) {x y : Nat}
    (h : (order (nameCutPresent g a)).lt y x) :
    (nameOrder g).lt (cutForward g a y) (cutForward g a x) := by
  rcases (cutComparison g a _ _).mp h with ⟨hy,hx|hxy⟩|⟨hy,hx,hxy⟩
  · unfold cutForward
    rw [ite_eq_left hy,ite_eq_right hx]
    apply Or.inl
    rw [decoded]
    have e := (cutSelectExact _ _ _).mp hx
    omega
  · by_cases hx : unary (cutSelect g a) x=0
    · unfold cutForward
      rw [ite_eq_left hy,ite_eq_left hx]
      exact .inr (by rw [decoded,decoded]; exact ⟨rfl,hxy⟩)
    · unfold cutForward
      rw [ite_eq_left hy,ite_eq_right hx]
      apply Or.inl
      rw [decoded]
      have e := (cutSelectExact _ _ _).mp hx
      omega
  · unfold cutForward
    rw [ite_eq_right hy,ite_eq_right hx]
    exact hxy

theorem cutBackwardMono {g a x y : Nat}
    (hxy : (nameOrder g).lt y x) (hxa : (nameOrder g).lt x a) :
    (order (nameCutPresent g a)).lt y x := by
  have hya := (nameOrder g).trans hxy hxa
  apply (cutComparison g a _ _).mpr
  by_cases hx : (decode x).1=0 <;> by_cases hy : (decode y).1=0
  · have x0 : unary (cutSelect g a) x=0 := Classical.byContradiction
      (fun e => ((cutSelectExact _ _ _).mp e).1 hx)
    have y0 : unary (cutSelect g a) y=0 := Classical.byContradiction
      (fun e => ((cutSelectExact _ _ _).mp e).1 hy)
    change nameLt g y x at hxy
    unfold nameLt at hxy
    rw [hx,hy] at hxy
    have hl : (decode y).2 < (decode x).2 := by
      rcases hxy with h|⟨_,h⟩
      · omega
      · exact h
    -- The comparison in the complement is numeric pairing order.
    have hn : y<x := by
      rw [←encoded y,←encoded x,hx,hy]
      exact Nat.lt_of_succ_lt_succ ((Graded.Wide.rowLt 0 _ _).mpr hl)
    exact .inl ⟨y0,.inr hn⟩
  · change nameLt g y x at hxy
    rcases hxy with h|⟨h,_⟩ <;> omega
  · have y0 : unary (cutSelect g a) y=0 := Classical.byContradiction
      (fun e => ((cutSelectExact _ _ _).mp e).1 hy)
    exact .inl ⟨y0,.inl ((cutSelectExact _ _ _).mpr ⟨hx,hxa⟩)⟩
  · exact .inr ⟨(cutSelectExact _ _ _).mpr ⟨hy,hya⟩,
      (cutSelectExact _ _ _).mpr ⟨hx,hxa⟩,hxy⟩

/-- Exact padded certificate order at every positive-width name, in
both rank-comparison directions. No surjectivity of a particular
numerical coding map is presupposed: the two explicit order embeddings
suffice. -/
theorem cutExactRank (g a : Nat) (ha : (decode a).1≠0) :
    Same (descent (order (nameCutPresent g a))) (position (nameOrder g) a) := by
  constructor
  · have b := mapBounded (E:=order (nameCutPresent g a)) (F:=nameOrder g)
      (C:=below (nameOrder g) a) (cutForward g a) (fun _ => True)
      (fun _ _ => trivial) (fun h _ => cutForwardMono g a h) _
      (rootBound _) (fun _ _ => trivial) (fun _ _ => cutForwardBelow ha)
    exact compareRanks _ b (positionSpec _ _).2
  · have b := mapBounded (E:=nameOrder g) (F:=order (nameCutPresent g a))
      (C:=whole) id (below (nameOrder g) a)
      (fun h p => (nameOrder g).trans h p) (fun h p => cutBackwardMono h p)
      _ (positionSpec _ _).1 (fun _ h => h) (fun _ _ => trivial)
    exact compareRanks _ b (rootCovers _)

#print axioms nameCutStock
#print axioms cutExactRank
#print axioms selectInfinite
#print axioms exactNames
end
end NativeQuery.GradeRankSelector
