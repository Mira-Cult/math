import StockSponsorRoutePrice
/-!
**Search terms** · principal guard insertion | actual incidence |
old guard shifts | role preserving thinning | numerical recipe coordinates

Only successful source incidences are used. The numerical version omits
the bounds tests. It never resolves a row by searching for a formula.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockLogicalBase (Side physical older keepL keepR)
open StockLogicalInput23 (GuardKey GuardOrigin GuardRoute guardKeys keyIndex oldGuards openedGuards ScopeArc)
open StockCanonicalArc (Wanted incidence guardIndex formIndex)


namespace Paths

def left0 (c : Ctx) := (freeGuards c).length

def right0 (c : Ctx) (q : Seq) := (freeGuards c).length + q.ant.length

def inherited (c : Ctx) (n : Nat) (r : GuardRoute) :=
  match r.origin with
  | .old p => n + Port.coord p (guardKeys c)
  | .introAt i => i

def indices (c : Ctx) (q : Seq) (a : ScopeArc) :=
  let n := a.formArc.added.length
  a.guards.map (inherited c n) ++ a.formArc.lhs.map (physical c q n) ++
    a.formArc.rhs.map (physical c q n)

theorem guards {c : Ctx} {n : Nat} {p : GuardRoute} {i : Nat}
    (h : guardIndex c n p.origin = some i) : i = inherited c n p := by
  unfold inherited
  cases e : p.origin with
  | old k =>
    rw [e,guardIndex] at h
    obtain ⟨j,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← Port.located hk]
  | introAt j =>
    rw [e,guardIndex] at h
    split at h
    · cases h; rfl
    · contradiction

theorem forms {c : Ctx} {q : Seq} {n i : Nat} {s : StockLogicalBase.Origin}
    (h : formIndex c q n s = some i) : i = physical c q n s := by
  unfold formIndex at h
  change (if _ then some (physical c q n s) else none) = some i at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem mapped {f : A → Option B} {g : A → B}
    (correct : ∀ p b, f p = some b → b = g p)
    {ps : List A} {is : List B} (e : ps.mapM f = some is) : is = ps.map g := by
  induction ps generalizing is with
  | nil => cases e; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at e
    obtain ⟨v,h,eq⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨l,t,r⟩ := Option.bind_eq_some_iff.mp eq
    cases r
    rw [List.map_cons,correct p _ h,ih t]

theorem actual {c : Ctx} {q : Seq} {a : ScopeArc} {is : List Nat}
    (h : incidence c q a = some is) : is = indices c q a := by
  simp only [incidence,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,one,_,two,_,three,e⟩ := h
  cases e
  rw [mapped (fun _ _ => guards) one,mapped (fun _ _ => forms) two,
    mapped (fun _ _ => forms) three]
  rfl

def guardsAt (c : Ctx) (n : Nat) :=
  (guardKeys c).map fun q => n + Port.coord q (guardKeys c)

def openIndex (c : Ctx) (n : Nat) (s : SortTy) (i : Nat) (q : GuardKey) :=
  if q.sort = s then
    if q.index = 0 then i else n + Port.coord ⟨q.sort,q.index-1⟩ (guardKeys c)
  else n + Port.coord q (guardKeys c)

def freshAt (c : Ctx) (n : Nat) (s : SortTy) (i : Nat) :=
  (guardKeys (c.push s)).map (openIndex c n s i)

theorem old_eq (c : Ctx) (n : Nat) :
    (oldGuards c).map (inherited c n) = guardsAt c n := by
  rw [oldGuards,List.map_map]
  rfl

theorem open_eq (c : Ctx) (n : Nat) (s : SortTy) (i : Nat) :
    (openedGuards c s i).map (inherited c n) = freshAt c n s i := by
  rw [openedGuards,List.map_map]
  apply List.map_congr_left
  intro q _
  by_cases e : q.sort = s <;> by_cases d : q.index = 0 <;>
    simp [e,d,openIndex,inherited]

def stretch (n start count : Nat) := (List.range count).map fun i => n+(start+i)

def onLeft (c : Ctx) (n start count : Nat) :=
  stretch (n+left0 c) start count

def onRight (c : Ctx) (q : Seq) (n start count : Nat) :=
  stretch (n+left0 c+q.ant.length) start count

theorem olderL (c : Ctx) (q : Seq) (n i k : Nat) :
    (older .left i k).map (physical c q n) = onLeft c n i k := by
  rw [older,List.map_map]
  rfl

theorem olderR (c : Ctx) (q : Seq) (n i k : Nat) :
    (older .right i k).map (physical c q n) = onRight c q n i k := by
  rw [older,List.map_map]
  rfl

end Paths

#print axioms Paths.actual
end StockSponsor.Static
