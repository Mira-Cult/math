import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaint
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawPaintRows
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockScopeReady (Ren mapSign mapRow mapFrame readMap)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedPRRawRoles (big bigEval)
open StockIndexedUnifiedFiniteWords
open StockIndexedUnifiedPRRawPaint (paintPR paintFromWord)

def signPR {n : Nat} (a rho : PR n) : PR n :=
  pushPR (field a 0) (pushPR (two paintPR (field a 1) rho) .zero)

def rowPR {n : Nat} (row rho : PR n) : PR n :=
  node2 19 (field row 1) (signPR (field row 2) rho)

def readPR {n : Nat} (r rho : PR n) : PR n :=
  node3 20 (field r 1) (field r 2) (signPR (field r 3) rho)

theorem signExact {k n : Nat} (a ρ : PR n) (args : Fin n → Nat) (m : Signed) (R : Ren k)
    (old : a.eval args = signWord m) (ren : ρ.eval args = renWord R) :
    (signPR a ρ).eval args = signWord (mapSign R m) := by
  cases m <;> simp [signPR,runPush,fieldRun,runTwo,old,ren,signWord,inspectNode,mapSign,paintFromWord,PR.eval]
  all_goals rfl

theorem rowExact {k n : Nat} (row ρ : PR n) (args : Fin n → Nat) (m : Row) (R : Ren k)
    (old : row.eval args = rowWord m) (ren : ρ.eval args = renWord R) :
    (rowPR row ρ).eval args = rowWord (mapRow R m) := by
  rw [rowPR,node2Exact,signExact (field row 2) ρ args m.sign R (by simp [fieldRun,old,rowWord,inspectNode]) ren]
  simp [fieldRun,old,rowWord,mapRow,inspectNode]

theorem readExact {k n : Nat} (r ρ : PR n) (args : Fin n → Nat) (R : Ren k)
    {F : Frame} {role : Role} {m : Signed} (p : Read F role m)
    (old : r.eval args = readWord p) (ren : ρ.eval args = renWord R) :
    (readPR r ρ).eval args = readWord (readMap R p) := by
  rw [readPR,node3Exact,signExact (field r 3) ρ args m R (by simp [fieldRun,old,readWord,inspectNode]) ren]
  simp [fieldRun,old,readWord,readMap,inspectNode]

/-- Coproduct fold on raw predecessor vector pairs; the right tail is
strictly smaller, even if the chosen mapped output grows. -/
def mapStep (f : PR 2) : PR 3 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let cfg := PR.proj 2
  let p := one pred w
  chooseZero w .zero (pushPR (two f (one first p) cfg) (priorPR w (one second p) t))

def mapModel (f : PR 2) (w t cfg : Nat) : Nat :=
  if w=0 then 0 else
    let p := decode (w-1)
    encode (test f p.1 cfg) (inspectWord t (w-(p.2+1)))+1

theorem mapRun (f : PR 2) (w t cfg : Nat) : run3 (mapStep f) w t cfg = mapModel f w t cfg := by
  unfold run3 mapStep mapModel
  simp only [runChoose,runPush,runOne,runPred,runFirst,runSecond,priorEval,runTwo,PR.eval]
  rfl

def mapRel (f : PR 2) (cfg : Nat) (w r : Nat) : Prop :=
  ∀ xs : List Nat, vec xs = w → r = vec (xs.map fun h => test f h cfg)

theorem mapLocal (f : PR 2) (cfg w t : Nat) (prior : OnTable (mapRel f cfg) w t) :
    mapRel f cfg w (run3 (mapStep f) w t cfg) := by
  intro xs same
  subst w
  rw [mapRun]
  cases xs with
  | nil => rfl
  | cons a q =>
    have h := prior _ (Nat.lt_succ_of_le (leEncodeRight a (vec q))) q rfl
    change mapModel f (encode a (vec q)+1) t cfg = _
    rw [mapModel,ite_eq_right (by omega),Nat.add_sub_cancel,decoded]
    change encode _ (inspectWord t (vec (a::q)-(vec q+1)))+1 = _
    rw [h]
    rfl

def mapVec (f : PR 2) : PR 2 := appendAt (mapStep f)

theorem mapVecExact (f : PR 2) (xs : List Nat) (cfg : Nat) :
    test (mapVec f) (vec xs) cfg = vec (xs.map fun h => test f h cfg) :=
  courseAtExact (mapStep f) cfg (mapRel f cfg) (mapLocal f cfg) _ xs rfl

def framePR : PR 2 := mapVec (rowPR (.proj 0) (.proj 1))

theorem frameExact {k : Nat} (ρ : Ren k) (F : Frame) :
    test framePR (frameWord F) (renWord ρ) = frameWord (mapFrame ρ F) := by
  rw [framePR,frameWord,mapVecExact,frameWord,mapFrame,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  exact rowExact (.proj 0) (.proj 1) (cons (rowWord row) (cons (renWord ρ) Fin.elim0)) row ρ rfl rfl

def roofStep : PR 2 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let f := field w
  let c := fun i => priorPR w (f i) tab
  matchTag w 0 (inc (f 2))
    (matchTag w 3 (c 1) (matchTag w 4 (big (c 1) (c 2)) (matchTag w 5 (big (c 1) (c 2))
    (matchTag w 6 (c 2) (matchTag w 8 (big (c 1) (c 2)) (matchTag w 9 (big (c 1) (c 2))
    (matchTag w 10 (c 1) (matchTag w 11 (big (c 1) (c 2)) (matchTag w 12 (c 2) .zero)))))))))

def roofModel (w t : Nat) : Nat :=
  let f := inspectWord w
  let c := fun i => inspectWord t (w-(f i+1))
  if f 0=0 then f 2+1 else if f 0=3 then c 1 else if f 0=4 then max (c 1) (c 2)
  else if f 0=5 then max (c 1) (c 2) else if f 0=6 then c 2 else if f 0=8 then max (c 1) (c 2)
  else if f 0=9 then max (c 1) (c 2) else if f 0=10 then c 1 else if f 0=11 then max (c 1) (c 2)
  else if f 0=12 then c 2 else 0

theorem roofRun (w t : Nat) : test roofStep w t = roofModel w t := by
  unfold test roofStep roofModel
  simp only [matchTagRun,fieldRun,priorEval,bigEval,runInc,PR.eval]
  rfl

def RoofRel (w r : Nat) : Prop := ∀ a : E, termWord a=w → r=a.roof

set_option linter.unusedSimpArgs false in
theorem roofLocal (w t : Nat) (prior : OnTable RoofRel w t) : RoofRel w (test roofStep w t) := by
  intro e word
  subst w
  rw [roofRun]
  have below (tag : Nat) (xs : List Nat) (a : E)
      (parent : termWord e = nodeCode tag xs) (m : termWord a ∈ xs) := by
    have h : termWord a < termWord e := by rw [parent]; exact inNodeStrict _ _ _ m
    simpa only [parent] using prior _ h a rfl
  cases e
  case succ a =>
    have h := below 3 [termWord a] a rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h]
  case add a b =>
    have h := below 4 [termWord a,termWord b] a rfl (by simp)
    have g := below 4 [termWord a,termWord b] b rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h,g]
  case mul a b =>
    have h := below 5 [termWord a,termWord b] a rfl (by simp)
    have g := below 5 [termWord a,termWord b] b rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h,g]
  case abs s a =>
    have h := below 6 [s,termWord a] a rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h]
  case eq a b =>
    have h := below 8 [termWord a,termWord b] a rfl (by simp)
    have g := below 8 [termWord a,termWord b] b rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h,g]
  case ap a b =>
    have h := below 9 [termWord a,termWord b] a rfl (by simp)
    have g := below 9 [termWord a,termWord b] b rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h,g]
  case neg a =>
    have h := below 10 [termWord a] a rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h]
  case conj a b =>
    have h := below 11 [termWord a,termWord b] a rfl (by simp)
    have g := below 11 [termWord a,termWord b] b rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h,g]
  case all s a =>
    have h := below 12 [s,termWord a] a rfl (by simp)
    simp [roofModel,termWord,inspectNode,E.roof,h]
  all_goals simp [roofModel,termWord,inspectNode,E.roof]

def roofPR : PR 1 := appendPR roofStep

theorem roofExact (a : E) : Aperture.Code.unary roofPR (termWord a) = a.roof :=
  courseCorrect roofStep RoofRel roofLocal _ a rfl

def boundStep : PR 2 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let p := one pred w
  let row := one first p
  let tail := one second p
  chooseZero w .zero (big (one roofPR (field (field row 2) 1)) (priorPR w tail tab))

def BoundRel (w r : Nat) : Prop := ∀ F : Frame, frameWord F=w → r=bound (bracket F)

theorem boundLocal (w t : Nat) (prior : OnTable BoundRel w t) : BoundRel w (test boundStep w t) := by
  intro F word
  subst w
  cases F with
  | nil => rfl
  | cons row F =>
    have e := prior (frameWord F) (Nat.lt_succ_of_le (leEncodeRight (rowWord row) (frameWord F))) F rfl
    unfold test boundStep
    rw [runChoose]
    change (if encode (rowWord row) (frameWord F)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega),bigEval,priorEval,runOne,fieldRun,fieldRun,
      runOne,runOne,runPred,runOne,runOne,runPred]
    change max (Aperture.Code.unary roofPR
      (inspectWord (inspectWord (Aperture.Code.unary first ((encode (rowWord row) (frameWord F)+1)-1)) 2) 1))
      (inspectWord t (encode (rowWord row) (frameWord F)+1-
        (Aperture.Code.unary second ((encode (rowWord row) (frameWord F)+1)-1)+1))) = _
    rw [Nat.add_sub_cancel,runFirst,decoded,runSecond,decoded]
    change max (Aperture.Code.unary roofPR (inspectWord (inspectWord (rowWord row) 2) 1))
      (inspectWord t (frameWord (row::F)-(frameWord F+1))) = _
    rw [e]
    rcases row with ⟨role,m⟩
    cases m <;> simp [rowWord,signWord,inspectNode,roofExact,StockIndexedCutTree.ITree.bracket_cons,bound]

def boundPR : PR 1 := appendPR boundStep

theorem boundExact (F : Frame) : Aperture.Code.unary boundPR (frameWord F) = bound (bracket F) :=
  courseCorrect boundStep BoundRel boundLocal _ F rfl

theorem actualFreshNominal {k : Nat} (ρ : Ren k) (F : Frame) :
    Aperture.Code.unary boundPR (test framePR (frameWord F) (renWord ρ)) =
      bound (bracket (mapFrame ρ F)) := by rw [frameExact,boundExact]

#print axioms frameExact
#print axioms actualFreshNominal
end StockIndexedUnifiedPRRawPaintRows
