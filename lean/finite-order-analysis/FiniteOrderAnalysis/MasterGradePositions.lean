import FiniteOrderAnalysis.TaggedPresentations
import GradedClocks.Internal.ApertureWideLiteral

namespace FiniteOrderAnalysis.MasterGradePositions
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Descent Aperture.Tree
open Aperture.Levels Aperture.Levels.Zero
open FiniteOrderAnalysis.TaggedPresentations FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

/-- A map preserves rank comparison on a downward closed segment. -/
theorem mapBounded {E F : Order} (f : Nat → Nat) (P : Nat → Prop)
    (down : ∀ {x y}, E.lt x y → P y → P x)
    (mono : ∀ {x y}, E.lt x y → P y → F.lt (f x) (f y))
    (t : Tree Nat) {A C : Segment}
    (b : bounded E t A) (hP : ∀ x, A x → P x)
    (hC : ∀ x, A x → C (f x)) : bounded F t C := by
  induction t generalizing A C with
  | leaf => trivial
  | node q ih =>
    intro i
    obtain ⟨x,hx,hr⟩ := b i
    exact ⟨f x,hC x hx,ih i hr (fun _ e => down e (hP x hx)) (fun _ e => mono e (hP x hx))⟩

abbrev master := Graded.Wide.literalOrder
def gradeRoot (g : Nat) := encode g 0
def embedRow (g d n : Nat) := encode g (Graded.Wide.row d n)
def isValid (x : Nat) := valid (Graded.capOmega true) (unpack (x+1))

theorem wordMaster (x : Nat) :
    unpack (x+1) = (decode x).1 :: unpack (decode x).2 := by rw [unpack]

theorem validMaster (x : Nat) :
    isValid x = valid (Graded.Wide.board (decode x).1) (unpack (decode x).2) := by
  simp only [isValid,wordMaster,Graded.capOmega,Graded.Wide.board,valid]

theorem rootValid (g : Nat) : isValid (gradeRoot g) = true := by
  simp [validMaster,gradeRoot,decoded,unpack,valid]

theorem masterLt (y x : Nat) :
    master.lt y x ↔ if isValid y then
      isValid x = true ∧ ((decode y).1 < (decode x).1 ∨
        (decode y).1 = (decode x).1 ∧ before (unpack (decode y).2) (unpack (decode x).2) = true)
      else isValid x = true ∨ y < x := by
  change earlier (Graded.capOmega true) (y+1) (x+1) = true ↔ _
  unfold earlier
  change (if isValid y then isValid x && before (unpack (y+1)) (unpack (x+1))
    else isValid x || decide (y+1<x+1)) = true ↔ _
  rw [wordMaster,wordMaster]
  cases isValid y <;> simp [before]

theorem tailNonzero (t : Nat) : before (unpack t) [] = true ↔ t≠0 := by
  cases t <;> simp [unpack,before]

theorem precedesRoot (g x : Nat) :
    master.lt x (gradeRoot g) ↔
    isValid x = false ∨ ((decode x).1 < g ∨ (decode x).1 = g ∧ (decode x).2≠0) := by
  rw [masterLt,rootValid,gradeRoot,decoded,show unpack 0=[] by simp [unpack],tailNonzero]
  cases isValid x <;> simp

theorem rowComparison (g d x y : Nat) (h : (Graded.Code.historyOrder g d).lt x y) :
    master.lt (embedRow g d x) (embedRow g d y) := by
  change earlier (Graded.cap g d true) x y = true at h
  change earlier (Graded.capOmega true) (embedRow g d x+1) (embedRow g d y+1) = true
  have word (z : Nat) : unpack (embedRow g d z+1) = g::d::unpack z := by
    simp [embedRow,wordMaster,decoded,Graded.Wide.rowWord]
  have validEq (z : Nat) :
      valid (Graded.capOmega true) (unpack (embedRow g d z+1)) = valid (Graded.cap g d true) (unpack z) := by
    rw [word]; rfl
  simp only [earlier,word,before,Nat.lt_irrefl,decide_false,Bool.false_or,
    beq_self_eq_true,Bool.true_and] at ⊢
  have numEq : embedRow g d x + 1 < embedRow g d y + 1 ↔ x<y := by
    have := Graded.Wide.rowLt g (Graded.Wide.row d x) (Graded.Wide.row d y)
    exact this.trans (Graded.Wide.rowLt d x y)
  simp only [numEq] at ⊢
  exact h

theorem rowBelow (g d x : Nat) : master.lt (embedRow g d x) (gradeRoot g) := by
  apply (precedesRoot _ _).mpr
  exact .inr (.inr (by simp [embedRow,decoded,Graded.Wide.row]))

theorem lowerRoot (g : Nat) : level (g+2) true ≼ position master (gradeRoot g) := by
  apply (history (k:=g+2) (by omega) true _).mpr
  intro d
  have b := rootBound (Graded.Code.historyOrder g d)
  have mapped := mapBounded (C:=below master (gradeRoot g)) (embedRow g d) (fun _ => True) (fun _ _ => trivial)
    (fun h _ => rowComparison g d _ _ h) _ b (fun _ _ => trivial) (fun x _ => rowBelow g d x)
  exact compareRanks master mapped (positionSpec master _).2

/-- The finite roster paying for every valid predecessor through
width d at grade g and every complete preceding grade. -/
def rows (g d : Nat) : List (Nat × Present (g+2)) :=
  ((List.finRange g).map fun h => (h.val+1,widePresent h.val (g+2) (by omega))) ++
  ((List.finRange (d+1)).map fun e => (g+1+e.val,fixedPresent g e.val (g+2) (by omega)))

def finite (g d : Nat) : Present (g+2) :=
  taggedPresent (by omega) (numericPresent (g+2) (by omega)) (rows g d)

theorem pickUnique {α : Type} (base : α) {ps : List (Nat × α)} {i : Nat} {p : α}
    (h : (i,p)∈ps) (hu : ∀ q ∈ ps, q.1 = i → q.2=p) :
    pick base ps i = p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    simp only [TaggedPresentations.pick]
    split
    · exact hu q (by simp) (by omega)
    · have hm : (i,p)∈ps := by
        rcases List.mem_cons.mp h with e|h
        · exact False.elim (‹¬i=q.1› (congrArg Prod.fst e))
        · exact h
      exact ih hm (fun q h e => hu q (List.mem_cons_of_mem _ h) e)

theorem pickPrev (g d h : Nat) (hh : h<g) :
    pick (numericPresent (g+2) (by omega)) (rows g d) (h+1) =
      widePresent h (g+2) (by omega) := by
  apply pickUnique
  · apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨⟨h,hh⟩,by simp,rfl⟩
  · intro q hq he
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      have e : i.val=h := by omega
      have hfin : i = ⟨h,hh⟩ := Fin.ext e
      subst i; rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      simp at he
      omega

theorem pickWidth (g d j : Nat) (hj : j≤d) :
    pick (numericPresent (g+2) (by omega)) (rows g d) (g+1+j) =
      fixedPresent g j (g+2) (by omega) := by
  apply pickUnique
  · apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨⟨j,by omega⟩,by simp,rfl⟩
  · intro q hq he
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      simp at he
      omega
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      have e : i.val=j := by omega
      rw [e]

theorem pickZero (g d : Nat) :
    pick (numericPresent (g+2) (by omega)) (rows g d) 0 =
      numericPresent (g+2) (by omega) := by
  have h (q) (hq : q ∈ rows g d) : q.1≠0 := by
    rcases List.mem_append.mp hq with hq|hq <;>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq <;> simp
  generalize rows g d = ps at *
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    simp only [TaggedPresentations.pick,ite_eq_right (Ne.symm (h q (by simp)))]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))


abbrev gradeOf (n : Nat) := (decode n).1
abbrev tailOf (n : Nat) := (decode n).2
abbrev widthOf (n : Nat) := (decode (tailOf n-1)).1
abbrev wordOf (n : Nat) := (decode (tailOf n-1)).2

def Within (g d x : Nat) : Prop :=
  isValid x = false ∨ gradeOf x < g ∨
    gradeOf x = g ∧ tailOf x ≠ 0 ∧ widthOf x ≤ d

theorem widthWord (n : Nat) (hn : tailOf n ≠ 0) :
    unpack (tailOf n) = widthOf n :: unpack (wordOf n) := by
  have e : tailOf n = (tailOf n-1)+1 := by omega
  calc
    unpack (tailOf n) = unpack ((tailOf n-1)+1) := congrArg unpack e
    _ = widthOf n :: unpack (wordOf n) := by rw [unpack]

theorem beforeWidths {x y : Nat} (hy : tailOf y ≠ 0)
    (h : before (unpack (tailOf x)) (unpack (tailOf y))=true) :
    tailOf x ≠ 0 ∧ (widthOf x < widthOf y ∨
      widthOf x = widthOf y ∧ before (unpack (wordOf x)) (unpack (wordOf y))=true) := by
  have hx : tailOf x ≠ 0 := by
    intro e; rw [e,show unpack 0=[] by simp [unpack]] at h
    cases h
  exact ⟨hx,by rw [widthWord _ hx,widthWord _ hy] at h; simpa [before] using h⟩

theorem withinDown {g d x y} (hx : Within g d x) (hy : master.lt y x) : Within g d y := by
  by_cases v : isValid y = true
  · have hb := (masterLt y x).mp hy
    rw [ite_eq_left v] at hb
    obtain ⟨vx,hb⟩ := hb
    change gradeOf y < gradeOf x ∨ gradeOf y = gradeOf x ∧
      before (unpack (tailOf y)) (unpack (tailOf x))=true at hb
    rcases hx with h|h|⟨e,n,w⟩
    · simp [vx] at h
    · exact .inr (.inl (by rcases hb with h'|⟨h',_⟩ <;> omega))
    · rcases hb with e'|⟨e',b⟩
      · exact .inr (.inl (by omega))
      · obtain ⟨hn,hw⟩ := beforeWidths n b
        exact .inr (.inr ⟨e'.trans e,hn,by rcases hw with h|⟨h,_⟩ <;> omega⟩)
  · exact .inl (Bool.eq_false_iff.mpr v)

theorem belowRootWithin {g x : Nat} (h : master.lt x (gradeRoot g)) :
    Within g (widthOf x) x := by
  rcases (precedesRoot _ _).mp h with hv|hv|⟨he,hn⟩
  · exact .inl hv
  · exact .inr (.inl hv)
  · exact .inr (.inr ⟨he,hn,Nat.le_refl _⟩)

def mapName (g x : Nat) : Nat :=
  if isValid x then
    if gradeOf x < g then encode (gradeOf x+1) (tailOf x)
    else encode (g+1+widthOf x) (wordOf x)
  else encode 0 x

theorem mapInvalid (g x : Nat) (h : isValid x=false) :
    mapName g x = encode 0 x := by simp [mapName,h]

theorem mapPrev (g x : Nat) (hv : isValid x=true) (h : gradeOf x<g) :
    mapName g x = encode (gradeOf x+1) (tailOf x) := by simp [mapName,hv,h]

theorem mapWidth (g x : Nat) (hv : isValid x=true) (h : gradeOf x=g) :
    mapName g x = encode (g+1+widthOf x) (wordOf x) := by simp [mapName,hv,h]

theorem finiteOne (g d y x : Nat) :
    (order (finite g d)).lt y x ↔
      (decode y).1 < (decode x).1 ∨
      (decode y).1 = (decode x).1 ∧ test
        (TaggedPresentations.pick (numericPresent (g+2) (by omega)) (rows g d) (decode x).1).code
        (decode y).2 (decode x).2 = 1 :=
  codeOne _ _ _ _

theorem numericOne {k} (hk : 2≤k) (y x : Nat) :
    test (numericPresent k hk).code y x = 1 ↔ y<x := by
  change test (paddedCut _ .zero) y x=1 ↔ y<x
  rw [paddedCutExact]
  change (if y<x then 1 else 0)=1 ↔ y<x
  split <;> simp_all

theorem wideOne (g k : Nat) (h : g+3≤k) (y x : Nat) :
    test (widePresent g k h).code y x=1 ↔ (Graded.Wide.historyOrder g).lt y x := by
  exact character (Graded.Wide.decides g) _ _

theorem fixedOne (g d k : Nat) (h : g+2≤k) (y x : Nat) :
    test (fixedPresent g d k h).code y x=1 ↔ (Graded.Code.historyOrder g d).lt y x := by
  exact character (Graded.Code.decides g d) _ _

theorem windowValid {g x : Nat} (h : gradeOf x=g) (hn : tailOf x≠0) :
    isValid x = valid (Graded.cap g (widthOf x) true) (unpack (wordOf x)) := by
  rw [validMaster]
  change valid (Graded.Wide.board (gradeOf x)) (unpack (tailOf x)) = _
  rw [h,widthWord _ hn]
  rfl

theorem mapMono {g d x y : Nat} (hx : Within g d x) (hy : master.lt y x) :
    (order (finite g d)).lt (mapName g y) (mapName g x) := by
  have hY := withinDown hx hy
  apply (finiteOne _ _ _ _).mpr
  cases vx : isValid x <;> cases vy : isValid y
  · have h := (masterLt y x).mp hy
    simp [vx,vy] at h
    rw [mapInvalid _ _ vx,mapInvalid _ _ vy,decoded,decoded,pickZero]
    exact .inr ⟨rfl,(numericOne _ _ _).mpr h⟩
  · have h := (masterLt y x).mp hy
    simp [vx,vy] at h
  · rw [mapInvalid _ _ vy]
    rcases hx with e|e|⟨e,n,w⟩
    · simp [vx] at e
    · rw [mapPrev _ _ vx e,decoded,decoded]
      exact .inl (by omega)
    · rw [mapWidth _ _ vx e,decoded,decoded]
      exact .inl (by omega)
  · have h := (masterLt y x).mp hy
    rw [ite_eq_left vy] at h
    change isValid x=true ∧ (gradeOf y<gradeOf x ∨ gradeOf y=gradeOf x ∧
      before (unpack (tailOf y)) (unpack (tailOf x))=true) at h
    rcases hY with hY|hY|⟨gy,ny,dy⟩ <;> rcases hx with hx|hx|⟨gx,nx,dx⟩
    · simp [vy] at hY
    · simp [vy] at hY
    · simp [vy] at hY
    · simp [vx] at hx
    · rw [mapPrev _ _ vx hx,mapPrev _ _ vy hY,decoded,decoded]
      rcases h.2 with e|⟨e,b⟩
      · exact .inl (by omega)
      · refine .inr ⟨by omega,?_⟩
        rw [pickPrev _ _ _ hx,wideOne]
        change earlier (Graded.Wide.board (gradeOf x)) (tailOf y) (tailOf x) = true
        have a := validMaster y
        have c := validMaster x
        change isValid y = valid (Graded.Wide.board (gradeOf y)) (unpack (tailOf y)) at a
        change isValid x = valid (Graded.Wide.board (gradeOf x)) (unpack (tailOf x)) at c
        rw [vy,e] at a
        rw [vx] at c
        simp [earlier,←a,←c,b]
    · rw [mapPrev _ _ vy hY,mapWidth _ _ vx gx,decoded,decoded]
      exact .inl (by omega)
    · simp [vx] at hx
    · rcases h.2 with e|⟨e,_⟩ <;> omega
    · rw [mapWidth _ _ vx gx,mapWidth _ _ vy gy,decoded,decoded]
      rcases h.2 with e|⟨e,b⟩
      · omega
      · obtain ⟨_,hwidth⟩ := beforeWidths nx b
        rcases hwidth with e|⟨e,b⟩
        · exact .inl (by omega)
        · refine .inr ⟨by omega,?_⟩
          rw [pickWidth _ _ _ dx,fixedOne]
          change earlier (Graded.cap g (widthOf x) true) (wordOf y) (wordOf x)=true
          have a := windowValid gy ny
          have c := windowValid gx nx
          rw [e,vy] at a
          rw [vx] at c
          simp [earlier,←a,←c,b]

theorem upperRoot (g : Nat) : position master (gradeRoot g) ≼ level (g+2) true := by
  apply Classical.byContradiction
  intro hn
  have hlt : Earlier (level (g+2) true) (position master (gradeRoot g)) := hn
  obtain ⟨x,hx,h⟩ := upperSegment master (positionSpec master (gradeRoot g)).1 hlt
  let d := widthOf x
  have hX : Within g d x := belowRootWithin hx
  have b := mapBounded (E:=master) (F:=order (finite g d))
    (mapName g) (Within g d) (fun h p => withinDown p h) (fun h p => mapMono p h)
    (position master x) (positionSpec master x).1 (fun _ h => withinDown hX h)
    (C:=whole) (fun _ _ => trivial)
  have up := compareRanks (order (finite g d)) b (rootCovers _)
  exact proper (by omega) (finite g d) true (Tree.trans h up)

theorem exactMasterRoot (g : Nat) : Same (position master (gradeRoot g)) (level (g+2) true) :=
  ⟨upperRoot g,lowerRoot g⟩

#print axioms exactMasterRoot
#print axioms lowerRoot
#print axioms pickPrev
#print axioms pickWidth
end
end FiniteOrderAnalysis.MasterGradePositions
