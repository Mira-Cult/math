import GradeRankSelector
import FiniteOrderAnalysis.Internal.ApertureOmegaHorizon

/-! Exact grade-local union rank names. Reclassify width-choice roots
as invalid numeric padding. Every other legal literal master code
retains its original comparison. A finite valid name in grade g
receives a literal Z_(g+2) certificate, even though earlier grade
blocks may have arbitrarily many widths. -/
namespace NativeQuery.LocalMasterSelector
open FiniteOrderAnalysis Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Descent Aperture.Tree
open Aperture.Levels
open FiniteOrderAnalysis.MasterGradePositions FiniteOrderAnalysis.TaggedPresentations FiniteOrderAnalysis.HenkinOrderClosure
open Z3Source Aperture.Formula
open Aperture.Code (E unary left right pair ltIf eqIf chooseZero constant pred one two sub)
noncomputable section

def goodCode : PR 1 := chooseZero Aperture.Code.second .zero Graded.Wide.literalValid
def Good (x : Nat) : Prop := isValid x=true ∧ tailOf x≠0

theorem goodExact (x : Nat) : Good x ↔ isValid x=true ∧ tailOf x≠0 := Iff.rfl

theorem goodCodeNonzero (x : Nat) : unary goodCode x≠0 ↔ Good x := by
  rw [goodExact]
  rw [goodCode,Aperture.Code.zeroEq,Aperture.Code.runSecond,Graded.Wide.literalValidEq]
  change (if tailOf x=0 then unary PR.zero x else if isValid x then 1 else 0) ≠ 0 ↔ _
  cases h : isValid x <;> by_cases t : tailOf x=0 <;> simp [t,unary,PR.eval]

instance (x : Nat) : Decidable (Good x) := inferInstanceAs (Decidable (_ ∧ _))

theorem rootBad (n : Nat) : ¬Good (gradeRoot n) := by
  rw [goodExact]
  simp [gradeRoot,tailOf,decoded]

def lt (y x : Nat) : Prop :=
  (¬Good y ∧ (Good x ∨ y<x)) ∨ (Good y ∧ Good x ∧ master.lt y x)

theorem ltWF : WellFounded lt := by
  have bad (x : Nat) (hx : ¬Good x) : Acc lt x := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      constructor
      intro y h
      rcases h with ⟨hy,h|h⟩|⟨_,e,_⟩
      · contradiction
      · exact ih _ h hy
      · contradiction
  constructor
  intro x
  induction x using master.wf.induction with
  | h x ih =>
    by_cases hx : Good x
    · constructor
      intro y h
      rcases h with ⟨hy,_⟩|⟨_,_,h⟩
      · exact bad _ hy
      · exact ih _ h
    · exact bad _ hx

def nameOrder : Order where
  lt := lt
  test := fun _ _ => Classical.propDecidable _
  irrefl := by intro x h; rcases h with ⟨h,e|e⟩|⟨_,_,h⟩; contradiction; omega; exact master.irrefl _ h
  trans := by
    intro x y z hxy hyz
    rcases hxy with ⟨hx,hy|hxy⟩|⟨hx,hy,hxy⟩
    · rcases hyz with ⟨e,_⟩|⟨_,hz,_⟩
      · exact False.elim (e hy)
      · exact .inl ⟨hx,.inl hz⟩
    · rcases hyz with ⟨_,hz|hyz⟩|⟨_,hz,_⟩
      · exact .inl ⟨hx,.inl hz⟩
      · exact .inl ⟨hx,.inr (by omega)⟩
      · exact .inl ⟨hx,.inl hz⟩
    · rcases hyz with ⟨e,_⟩|⟨_,hz,hyz⟩
      · exact False.elim (e hy)
      · exact .inr ⟨hx,hz,master.trans hxy hyz⟩
  total := by
    intro x y
    by_cases hx : Good x <;> by_cases hy : Good y
    · rcases master.total x y with e|h|h
      · exact .inl e
      · exact .inr (.inl (.inr ⟨hx,hy,h⟩))
      · exact .inr (.inr (.inr ⟨hy,hx,h⟩))
    · exact .inr (.inr (.inl ⟨hy,.inl hx⟩))
    · exact .inr (.inl (.inl ⟨hx,.inl hy⟩))
    · rcases Nat.lt_trichotomy x y with h|h|h
      · exact .inr (.inl (.inl ⟨hx,.inr h⟩))
      · exact .inl h
      · exact .inr (.inr (.inl ⟨hy,.inr h⟩))
  wf := ltWF

def nameProgram : PR 2 := paddedCut Graded.Wide.literal goodCode

theorem nameProgramExact (y x : Nat) :
    test nameProgram y x = if nameOrder.lt y x then 1 else 0 := by
  rw [nameProgram,paddedCutExact,Graded.Wide.literalSpec]
  letI : Decidable (lt y x) := Classical.propDecidable _
  change _ = if lt y x then 1 else 0
  by_cases hy : unary goodCode y=0 <;> by_cases hx : unary goodCode x=0
  · simp [lt,←goodCodeNonzero,hy,hx]
  · simp [lt,←goodCodeNonzero,hy,hx]
  · simp [lt,←goodCodeNonzero,hy,hx]
  · simp [lt,←goodCodeNonzero,hy,hx]

def prefixCode (g d : Nat) : PR 2 :=
  taggedSum Aperture.Code.first Aperture.Code.second (paddedCut (Graded.Code.program 0 0) .zero)
    (((List.finRange g).map fun h => (h.val+1,Graded.Wide.program h.val)) ++
     ((List.finRange (d+1)).map fun i => (g+1+i.val,Graded.Code.program g i.val)))

theorem prefixCodeEq (g d : Nat) : (finite g d).code = prefixCode g d := by
  unfold finite taggedPresent code prefixCode entries rows
  simp only [List.map_append,List.map_map]
  rfl

def backCode (g : Nat) : PR 1 :=
  let tag := Aperture.Code.first
  let item := Aperture.Code.second
  ltIf tag (constant (g+1)) (pair (one pred tag) item)
    (pair (constant g) (Aperture.Code.inc (pair (sub tag (constant (g+1))) item)))

def back (g z : Nat) : Nat :=
  if (decode z).1 < g+1 then encode ((decode z).1-1) (decode z).2
  else encode g (Graded.Wide.row ((decode z).1-(g+1)) (decode z).2)

theorem backCodeEq (g z : Nat) : unary (backCode g) z = back g z := by
  have oneE (f t : E) (s : Nat) : unary (one f t) s = unary f (unary t s) :=
    Aperture.Code.runOne _ _ _
  simp only [backCode,back,Aperture.Code.ltEq,Aperture.Code.runFirst,Aperture.Code.runSecond,
    Aperture.Code.constEq,Aperture.Code.pairEq,oneE,Aperture.Code.runPred,
    Aperture.Code.incEq,Aperture.Code.subEq,Graded.Wide.row]

theorem backMap (g y : Nat) (hy : Good y) (hg : gradeOf y≤g) :
    back g (mapName g y)=y := by
  obtain ⟨hv,hn⟩ := (goodExact _).mp hy
  by_cases h : gradeOf y<g
  · rw [mapPrev _ _ hv h,back,decoded,ite_eq_left (by omega : gradeOf y+1<g+1)]
    rw [show gradeOf y+1-1=gradeOf y by omega,encoded]
  · have ge : gradeOf y=g := by omega
    rw [mapWidth _ _ hv ge,back,decoded,ite_eq_right (by omega : ¬g+1+widthOf y<g+1)]
    rw [show g+1+widthOf y-(g+1)=widthOf y by omega]
    unfold Graded.Wide.row
    rw [encoded,←ge,show tailOf y-1+1=tailOf y by omega,encoded]

theorem mapBack (g z : Nat) (hz : (decode z).1≠0) (h : Good (back g z)) :
    mapName g (back g z)=z := by
  obtain ⟨hv,hn⟩ := (goodExact _).mp h
  by_cases e : (decode z).1<g+1
  · unfold back at hv ⊢
    rw [ite_eq_left e] at hv ⊢
    have p : gradeOf (encode ((decode z).1-1) (decode z).2) < g := by
      simp only [gradeOf,decoded]; omega
    rw [mapPrev _ _ hv p]
    simp only [gradeOf,tailOf,decoded]
    rw [show (decode z).1-1+1=(decode z).1 by omega,encoded]
  · unfold back at hv ⊢
    rw [ite_eq_right e] at hv ⊢
    rw [mapWidth _ _ hv (by simp only [gradeOf,decoded])]
    unfold Graded.Wide.row
    simp only [widthOf,wordOf,tailOf,decoded]
    rw [show encode ((decode z).1-(g+1)) (decode z).2 + 1 - 1 =
      encode ((decode z).1-(g+1)) (decode z).2 by omega,decoded]
    rw [show g+1+((decode z).1-(g+1))=(decode z).1 by omega,encoded]

def select (a : Nat) : PR 1 :=
  let back := backCode (gradeOf a)
  chooseZero Aperture.Code.first .zero
    (chooseZero (one goodCode back) .zero
      (two Graded.Wide.literal back (constant a)))

theorem selectExact (a z : Nat) : unary (select a) z≠0 ↔
    (decode z).1≠0 ∧ Good (back (gradeOf a) z) ∧ master.lt (back (gradeOf a) z) a := by
  have oneE (f t : E) (s : Nat) : unary (one f t) s = unary f (unary t s) :=
    Aperture.Code.runOne _ _ _
  simp only [select,Aperture.Code.zeroEq,Aperture.Code.runFirst,oneE,backCodeEq,
    Aperture.Code.applyTwo,Aperture.Code.constEq,Graded.Wide.literalSpec]
  by_cases h : (decode z).1=0 <;> by_cases e : unary goodCode (back (gradeOf a) z)=0 <;>
    by_cases p : master.lt (back (gradeOf a) z) a <;> simp_all [←goodCodeNonzero] <;> rfl

def cutCode (a : Nat) : PR 2 :=
  paddedCut (prefixCode (gradeOf a) (widthOf a)) (select a)

def cutPresent (a : Nat) : Present (gradeOf a+2) :=
  TaggedPresentations.cutPresent (by omega) (finite (gradeOf a) (widthOf a)) (select a)

theorem cutCodeEq (a : Nat) : (cutPresent a).code=cutCode a := by
  change paddedCut (finite _ _).code _ = _
  rw [prefixCodeEq]
  rfl

theorem cutStock (a : Nat) : ∃ p : Pf,
    infer (Ctx.empty (gradeOf a+2)) p=some ⟨[],[WO (formula (cutCode a))]⟩ :=
  ⟨(cutPresent a).proof,by rw [←cutCodeEq]; exact (cutPresent a).checked⟩

def selectProof (a : Nat) : Aperture.Tier.Source.Target.Input (gradeOf a+2) :=
  NativeCertificateSearch.search (gradeOf a+2) (cutCode a) (cutStock a)

def selectInfinite (a : Nat) := NativeChronologicalOracle.proofReader (selectProof a)

theorem selectProofCode (a : Nat) : (selectProof a).code=cutCode a := rfl

theorem selectedWithin (a : Nat) (ha : Good a) {z : Nat} (hz : unary (select a) z≠0) :
    Within (gradeOf a) (widthOf a) (back (gradeOf a) z) :=
  withinDown (.inr (.inr ⟨rfl,(goodExact _).mp ha |>.2,Nat.le_refl _⟩))
    ((selectExact _ _).mp hz).2.2

theorem selectedCompare (a : Nat) (ha : Good a) {z w : Nat}
    (hz : unary (select a) z≠0) (hw : unary (select a) w≠0) :
    (order (finite (gradeOf a) (widthOf a))).lt z w ↔
      master.lt (back (gradeOf a) z) (back (gradeOf a) w) := by
  obtain ⟨tz,gz,lz⟩ := (selectExact _ _).mp hz
  obtain ⟨tw,gw,lw⟩ := (selectExact _ _).mp hw
  have zEq := mapBack (gradeOf a) z tz gz
  have wEq := mapBack (gradeOf a) w tw gw
  constructor
  · intro h
    rcases master.total (back (gradeOf a) z) (back (gradeOf a) w) with e|h'|h'
    · have eq := zEq.symm.trans ((congrArg (mapName (gradeOf a)) e).trans wEq)
      exact False.elim ((Aperture.Levels.order _).irrefl _ (eq ▸ h))
    · exact h'
    · have t := mapMono (selectedWithin a ha hz) h'
      rw [zEq,wEq] at t
      exact False.elim ((Aperture.Levels.order _).irrefl _ ((Aperture.Levels.order _).trans h t))
  · intro h
    have t := mapMono (selectedWithin a ha hw) h
    rw [zEq,wEq] at t
    exact t

theorem cutComparison (a : Nat) (ha : Good a) (y x : Nat) :
    (order (cutPresent a)).lt y x ↔
      (unary (select a) y=0 ∧ (unary (select a) x≠0 ∨ y<x)) ∨
      (unary (select a) y≠0 ∧ unary (select a) x≠0 ∧
        master.lt (back (gradeOf a) y) (back (gradeOf a) x)) := by
  change test (paddedCut (finite _ _).code _) y x=1 ↔ _
  rw [paddedCutOne]
  constructor
  · rintro (h|⟨hy,hx,h⟩)
    · exact .inl h
    · exact .inr ⟨hy,hx,(selectedCompare a ha hy hx).mp h⟩
  · rintro (h|⟨hy,hx,h⟩)
    · exact .inl h
    · exact .inr ⟨hy,hx,(selectedCompare a ha hy hx).mpr h⟩

def forward (a z : Nat) :=
  if unary (select a) z=0 then gradeRoot z else back (gradeOf a) z

theorem forwardBelow (a : Nat) (ha : Good a) (z : Nat) :
    nameOrder.lt (forward a z) a := by
  unfold forward
  split
  · exact .inl ⟨rootBad _, .inl ha⟩
  · have h := (selectExact _ _).mp ‹_›
    exact .inr ⟨h.2.1,ha,h.2.2⟩

theorem rootIncreasing {y x : Nat} (h : y<x) : gradeRoot y < gradeRoot x := by
  simp only [gradeRoot,encode,Nat.add_zero]
  have p := Aperture.Code.triMono (y+1) x (by omega)
  rw [tri] at p
  omega

theorem forwardMono (a : Nat) (ha : Good a) {y x : Nat}
    (h : (order (cutPresent a)).lt y x) : nameOrder.lt (forward a y) (forward a x) := by
  rcases (cutComparison a ha y x).mp h with ⟨hy,hx|hxy⟩|⟨hy,hx,hxy⟩
  · unfold forward
    rw [ite_eq_left hy,ite_eq_right hx]
    exact .inl ⟨rootBad _, .inl ((selectExact _ _).mp hx).2.1⟩
  · unfold forward
    rw [ite_eq_left hy]
    split
    · exact .inl ⟨rootBad _, .inr (rootIncreasing hxy)⟩
    · exact .inl ⟨rootBad _, .inl ((selectExact _ _).mp ‹_›).2.1⟩
  · unfold forward
    rw [ite_eq_right hy,ite_eq_right hx]
    exact .inr ⟨((selectExact _ _).mp hy).2.1,((selectExact _ _).mp hx).2.1,hxy⟩

def backward (a y : Nat) := if Good y then mapName (gradeOf a) y else encode 0 y

theorem backSelected (a : Nat) (_ha : Good a) {y : Nat} (hy : Good y)
    (h : nameOrder.lt y a) : unary (select a) (mapName (gradeOf a) y)≠0 ∧
      back (gradeOf a) (mapName (gradeOf a) y)=y := by
  have hm : master.lt y a := by rcases h with ⟨e,_⟩|⟨_,_,e⟩; contradiction; exact e
  have hv := (goodExact _).mp hy |>.1
  have hg : gradeOf y≤gradeOf a := by
    have e := (masterLt y a).mp hm
    rw [ite_eq_left hv] at e
    change (decode y).1 ≤ (decode a).1
    rcases e.2 with q|⟨q,_⟩ <;> omega
  have b := backMap (gradeOf a) y hy hg
  refine ⟨(selectExact _ _).mpr ⟨?_,by rw [b]; exact hy,by rw [b]; exact hm⟩,b⟩
  by_cases c : gradeOf y<gradeOf a
  · rw [mapPrev _ _ hv c,decoded]; omega
  · rw [mapWidth _ _ hv (by omega),decoded]; omega

theorem backBad (a y : Nat) : unary (select a) (encode 0 y)=0 := by
  apply Classical.byContradiction
  intro h
  have e := (selectExact _ _).mp h
  have z := e.1
  rw [decoded] at z
  exact z rfl

theorem backwardMono (a : Nat) (ha : Good a) {y x : Nat}
    (h : nameOrder.lt y x) (hx : nameOrder.lt x a) :
    (order (cutPresent a)).lt (backward a y) (backward a x) := by
  have hy := nameOrder.trans h hx
  unfold backward
  by_cases xg : Good x <;> by_cases yg : Good y
  · rw [ite_eq_left xg,ite_eq_left yg]
    apply (cutComparison _ ha _ _).mpr
    have u := backSelected a ha yg hy
    have v := backSelected a ha xg hx
    refine .inr ⟨u.1,v.1,?_⟩
    rw [u.2,v.2]
    rcases h with ⟨h,_⟩|⟨_,_,h⟩; contradiction; exact h
  · rw [ite_eq_left xg,ite_eq_right yg]
    exact (cutComparison _ ha _ _).mpr (.inl ⟨backBad _ _,.inl (backSelected a ha xg hx).1⟩)
  · rcases h with ⟨e,_⟩|⟨_,e,_⟩ <;> contradiction
  · rw [ite_eq_right xg,ite_eq_right yg]
    have e : y<x := by rcases h with ⟨_,e|e⟩|⟨e,_,_⟩; contradiction; exact e; contradiction
    exact (cutComparison _ ha _ _).mpr (.inl ⟨backBad _ _,.inr
      (Nat.lt_of_succ_lt_succ ((Graded.Wide.rowLt 0 _ _).mpr e))⟩)

theorem cutExactRank (a : Nat) (ha : Good a) :
    Same (descent (order (cutPresent a))) (position nameOrder a) := by
  constructor
  · have b := mapBounded (E:=order (cutPresent a)) (F:=nameOrder)
      (C:=below nameOrder a) (forward a) (fun _ => True)
      (fun _ _ => trivial) (fun h _ => forwardMono a ha h) _
      (rootBound _) (fun _ _ => trivial) (fun _ _ => forwardBelow a ha _)
    exact compareRanks _ b (positionSpec _ _).2
  · have b := mapBounded (E:=nameOrder) (F:=order (cutPresent a))
      (C:=whole) (backward a) (below nameOrder a)
      (fun h p => nameOrder.trans h p) (fun h p => backwardMono a ha h p) _
      (positionSpec _ _).1 (fun _ h => h) (fun _ _ => trivial)
    exact compareRanks _ b (rootCovers _)

theorem rowGood (g d x : Nat) : Good (embedRow g d x) ↔ isValid (embedRow g d x)=true := by
  rw [goodExact]
  simp [embedRow,tailOf,decoded,Graded.Wide.row]

theorem rowMono (g d : Nat) {x y : Nat} (h : (Graded.Code.historyOrder g d).lt y x) :
    nameOrder.lt (embedRow g d y) (embedRow g d x) := by
  have p := rowComparison g d y x h
  have q := (masterLt _ _).mp p
  by_cases hy : Good (embedRow g d y) <;> by_cases hx : Good (embedRow g d x)
  · exact .inr ⟨hy,hx,p⟩
  · rw [ite_eq_left ((rowGood _ _ _).mp hy)] at q
    exact False.elim (hx ((rowGood _ _ _).mpr q.1))
  · exact .inl ⟨hy,.inl hx⟩
  · have e : isValid (embedRow g d y)=false := Bool.eq_false_iff.mpr (mt (rowGood _ _ _).mpr hy)
    rw [ite_eq_right (by simp [e])] at q
    exact .inl ⟨hy,.inr (q.resolve_left (mt (rowGood _ _ _).mpr hx))⟩

theorem firstGood : Good (embedRow 0 0 0) := by
  rw [rowGood,validMaster]
  simp [embedRow,decoded,Graded.Wide.rowWord,Graded.Wide.board,valid,unpack]

theorem exactNames : Same (descent nameOrder) (horizon true) := by
  constructor
  · apply Classical.byContradiction
    intro h
    obtain ⟨x,_,hx⟩ := upperSegment nameOrder (rootBound _) h
    have bound (a : Nat) (ha : Good a) : ¬horizon true ≼ position nameOrder a := by
      intro e
      have up : level (gradeOf a+2) true ≼ horizon true := by
        by_cases h : gradeOf a=0
        · rw [h]; exact Tree.trans (Zero.strictTwo true true).le (atLevel (by omega) true)
        · exact atLevel (by omega) true
      exact (Zero.proper (k:=gradeOf a+2) (by omega) (cutPresent a) true)
        (Tree.trans (Tree.trans up e) (cutExactRank a ha).2)
    by_cases e : Good x
    · exact bound x e hx
    · have t : nameOrder.lt x (embedRow 0 0 0) := .inl ⟨e,.inl firstGood⟩
      exact bound _ firstGood (Tree.trans hx ((reflects nameOrder _ _).mp t).le)
  · apply (allHistory true _).mpr
    intro k hk d
    exact Aperture.Levels.Omega.descends (embedRow (k-2) d) (rowMono _ _)

/-- Number of bad literal names strictly below a bad name. This is
an executable finite count, and can be fed to the ignored-query
script selector. The ordinal-value proof of its exact finite rank
belongs in the Mathlib adapter. -/
def badCount (a : Nat) : Nat :=
  ((List.range a).filter fun x => decide (unary goodCode x=0)).length

theorem badBelow (a : Nat) (ha : ¬Good a) (y : Nat) :
    nameOrder.lt y a ↔ unary goodCode y=0 ∧ y<a := by
  change lt y a ↔ _
  simp [lt,ha,←goodCodeNonzero]

#print axioms nameProgramExact
#print axioms cutStock
#print axioms cutExactRank
#print axioms exactNames
#print axioms selectInfinite
end
end NativeQuery.LocalMasterSelector
