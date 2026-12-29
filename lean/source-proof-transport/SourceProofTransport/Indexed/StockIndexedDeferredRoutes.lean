import SourceProofTransport.Indexed.StockIndexedReadyLookup
set_option autoImplicit false

/-! Role/slot control through a deferred logical shell, before any material
subtree is installed. Exact selected data can be a suspended producer.
No new lease; only the already chosen ordered operand is preserved. -/
namespace StockIndexedCutTree.Full.Graft.Deferred

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap)
open StockIndexedCutTree.AndGate (read_ext parentIndex readParent readParent_index)
open StockReadyAll (Value Env Cmd step)
open StockReadyMath (liftRead)
open Lookup (read_pull)

def exactRoute {C F : Frame} (m : ThinMap C F) {r : Role} {s : Signed}
    (d : Read F r s) (physical : Nat) : Prop := parentIndex m d.slot = some physical

theorem route_slot {C F : Frame} (m : ThinMap C F) {r : Role} {s : Signed}
    (d : Read F r s) (physical : Nat) (layout : exactRoute m d physical) :
    (readParent m d).slot = physical :=
  Option.some.inj ((readParent_index m d).symm.trans layout)

def newest {F : Frame} (row : Row) : Read (row::F) row.role row.sign :=
  ⟨0,by cases row; rfl⟩

theorem readNew {k : Nat} {C F D : Frame} {row : Row} (g : Env k C F)
    (value : Value k C row.sign) (route : ThinMap (row::F) D)
    (child : Read D row.role row.sign) (selects : exactRoute route child 0) :
    ((Env.cons value g).pull route).read child = value := by
  rw [read_pull]
  have atSlot := route_slot route child 0 selects
  rw [read_ext (readParent route child) (newest row) atSlot]
  cases row
  rfl

theorem readOld {k : Nat} {C F D : Frame} {row : Row} (g : Env k C F)
    (value : Value k C row.sign) (route : ThinMap (row::F) D)
    {r : Role} {s : Signed} (older : Read F r s) (child : Read D r s)
    (selects : exactRoute route child (older.slot+1)) :
    ((Env.cons value g).pull route).read child = g.read older := by
  rw [read_pull]
  have atSlot := route_slot route child (older.slot+1) selects
  rw [read_ext (readParent route child) (liftRead older row) atSlot,Env.read_old]

/-- Deterministic route from a source-derived positional equation.
The formula row is checked in its given slot, never searched. -/
def fromIndex {C : Frame} : (F : Frame) → (idx : Nat → Nat) →
    (∀ i row, F[i]? = some row → C[idx i]? = some row) → ThinMap C F
  | [],_,_ => .nil
  | row::F,idx,hit =>
    .cons (⟨idx 0,hit 0 row rfl⟩ : Read C row.role row.sign)
      (fromIndex F (fun i => idx (i+1)) (fun i r h => hit (i+1) r h))
termination_by structural F _ _ => F

theorem fromIndex_eval {C : Frame} (F : Frame) (idx : Nat → Nat)
    (hit : ∀ i row, F[i]? = some row → C[idx i]? = some row) (n : Nat) :
    parentIndex (fromIndex F idx hit) n =
      if n < F.length then some (idx n) else none := by
  induction F generalizing idx n with
  | nil => simp [fromIndex,parentIndex]
  | cons row F ih =>
    cases n with
    | zero => simp [fromIndex,parentIndex]
    | succ i =>
      change parentIndex (fromIndex F (fun n => idx (n+1)) _) i =
        if i+1 < F.length+1 then some (idx (i+1)) else none
      rw [ih]
      simp

def rotateSlot (p i : Nat) : Nat :=
  if i < p then i+1 else if i = p then 0 else i

def branchSlot (p i : Nat) : Nat :=
  if i = p then 0 else i+1

theorem rotateHit (x : Row) (P D : Frame) (i : Nat) (row : Row)
    (h : (P++x::D)[i]? = some row) :
    (x::(P++D))[rotateSlot P.length i]? = some row := by
  by_cases lt : i < P.length
  · rw [List.getElem?_append_left lt] at h
    rw [rotateSlot,ite_eq_left lt]
    change (P++D)[i]? = _
    rw [List.getElem?_append_left lt]
    exact h
  · by_cases e : i = P.length
    · subst i
      have pick : x = row := Option.some.inj (by simpa [List.getElem?_append_right] using h)
      simp [rotateSlot,pick]
    · have later : P.length+1 ≤ i := by omega
      have before : P.length ≤ i := by omega
      have succE : i-P.length = (i-1)-P.length+1 := by omega
      have prior : P.length ≤ i-1 := by omega
      have p0 : i = (i-1)+1 := by omega
      have original : D[(i-1)-P.length]? = some row := by
        rw [List.getElem?_append_right before,succE] at h
        exact h
      rw [rotateSlot,ite_eq_right lt,ite_eq_right e,p0]
      change (P++D)[i-1]? = _
      rw [List.getElem?_append_right prior]
      exact original

theorem branchHit (x old : Row) (P D : Frame) (i : Nat) (row : Row)
    (h : (P++x::D)[i]? = some row) :
    (x::(P++old::D))[branchSlot P.length i]? = some row := by
  by_cases e : i = P.length
  · subst i
    have pick : x = row := Option.some.inj (by simpa [List.getElem?_append_right] using h)
    simp [branchSlot,pick]
  · rw [branchSlot,ite_eq_right e]
    change (P++old::D)[i]? = _
    by_cases lt : i < P.length
    · rw [List.getElem?_append_left lt] at h ⊢
      exact h
    · have le : P.length ≤ i := by omega
      have d : i-P.length = (i-P.length-1)+1 := by omega
      rw [List.getElem?_append_right le,d] at h ⊢
      exact h

def rotate (x : Row) (P D : Frame) : ThinMap (x::(P++D)) (P++x::D) :=
  fromIndex _ (rotateSlot P.length) (rotateHit x P D)

def branch (x old : Row) (P D : Frame) : ThinMap (x::(P++old::D)) (P++x::D) :=
  fromIndex _ (branchSlot P.length) (branchHit x old P D)

def introduced (x : Row) (P D : Frame) : Read (P++x::D) x.role x.sign :=
  ⟨P.length,by simp⟩

theorem readInBounds {C : Frame} {r : Role} {s : Signed} (d : Read C r s) :
    d.slot < C.length := by
  by_cases h : d.slot < C.length
  · exact h
  have hit := d.hit
  have empty := List.getElem?_eq_none (l:=C) (i:=d.slot) (by omega)
  rw [empty] at hit
  contradiction

theorem rotate_exact (x : Row) (P D : Frame) {r : Role} {s : Signed}
    (d : Read (P++x::D) r s) :
    exactRoute (rotate x P D) d (rotateSlot P.length d.slot) := by
  unfold exactRoute rotate
  rw [fromIndex_eval,ite_eq_left (readInBounds d)]

theorem branch_exact (x old : Row) (P D : Frame) {r : Role} {s : Signed}
    (d : Read (P++x::D) r s) :
    exactRoute (branch x old P D) d (branchSlot P.length d.slot) := by
  unfold exactRoute branch
  rw [fromIndex_eval,ite_eq_left (readInBounds d)]

theorem cutPivot {k : Nat} {C : Frame} (x : Row) (P D : Frame)
    (g : Env k C (P++D)) (held : Value k C x.sign) :
    ((Env.cons held g).pull (rotate x P D)).read (introduced x P D) = held :=
  readNew g held _ _ (by simpa [introduced,rotateSlot] using
    (rotate_exact x P D (introduced x P D)))

theorem andChild {k : Nat} {C : Frame} (x f : Row) (P D : Frame)
    (g : Env k C (P++f::D)) (held : Value k C x.sign) :
    ((Env.cons held g).pull (branch x f P D)).read (introduced x P D) = held :=
  readNew g held _ _ (by simpa [introduced,branchSlot] using
    (branch_exact x f P D (introduced x P D)))

theorem andOtherParent {k : Nat} {C : Frame} (x f : Row) (P D : Frame)
    (g : Env k C (P++f::D)) (held : Value k C x.sign)
    {r : Role} {s : Signed} (d : Read (P++x::D) r s) (notPrincipal : d.slot ≠ P.length) :
    let old : Read (P++f::D) r s := ⟨d.slot,by
      have h := branchHit x f P D d.slot ⟨r,s⟩ d.hit
      rw [branchSlot,ite_eq_right notPrincipal] at h
      exact h⟩
    ((Env.cons held g).pull (branch x f P D)).read d = g.read old := by
  dsimp only
  apply readOld
  simpa [branchSlot,notPrincipal] using branch_exact x f P D d


/-- An emitter can present an opaque genuine route. The checked comparison
visits finite slots, including aliases that happen to carry equal rows. -/
def sameRoute {C F : Frame} (m n : ThinMap C F) : Bool :=
  (List.range F.length).all fun i => parentIndex m i == parentIndex n i

theorem sameRoute_slot {C F : Frame} {m n : ThinMap C F} (checked : sameRoute m n = true)
    {r : Role} {s : Signed} (d : Read F r s) :
    readParent m d = readParent n d := by
  apply read_ext
  have h : d.slot ∈ List.range F.length := List.mem_range.mpr (readInBounds d)
  have same := beq_iff_eq.mp (List.all_eq_true.mp checked _ h)
  rw [readParent_index m d,readParent_index n d] at same
  exact Option.some.inj same

theorem actualView_read {k : Nat} {C F D : Frame} (g : Env k C F)
    {m n : ThinMap F D} (checked : sameRoute m n = true)
    {r : Role} {s : Signed} (d : Read D r s) :
    (g.pull m).read d = (g.pull n).read d := by
  rw [read_pull,read_pull,sameRoute_slot checked d]

theorem actualCutView {k : Nat} {C : Frame} (x : Row) (P D : Frame)
    (g : Env k C (P++D)) (held : Value k C x.sign)
    (actual : ThinMap (x::(P++D)) (P++x::D)) (agrees : sameRoute actual (rotate x P D) = true) :
    ((Env.cons held g).pull actual).read (introduced x P D) = held :=
  (actualView_read (Env.cons held g) agrees _).trans (cutPivot x P D g held)

theorem actualAndView {k : Nat} {C : Frame} (x old : Row) (P D : Frame)
    (g : Env k C (P++old::D)) (held : Value k C x.sign)
    (actual : ThinMap (x::(P++old::D)) (P++x::D))
    (agrees : sameRoute actual (branch x old P D) = true) :
    ((Env.cons held g).pull actual).read (introduced x P D) = held :=
  (actualView_read (Env.cons held g) agrees _).trans (andChild x old P D g held)

theorem routeRebase {k : Nat} (R : StockScopeReady.Ren k) {C F : Frame}
    (m : ThinMap C F) {r : Role} {s : Signed} (d : Read F r s) :
    (readParent (StockScopeReady.thinMap R m) (StockScopeReady.readMap R d)).slot =
      (readParent m d).slot := by rw [Scope.readParent_map]; rfl

theorem sameRouteRebase {k : Nat} (R : StockScopeReady.Ren k) {C F : Frame}
    (m n : ThinMap C F) :
    sameRoute (StockScopeReady.thinMap R m) (StockScopeReady.thinMap R n) = sameRoute m n := by
  have len : (StockScopeReady.mapFrame R F).length = F.length := List.length_map ..
  simp only [sameRoute,len,Scope.parentIndex_map]

theorem capturedRebase {k : Nat} (R : StockScopeReady.Ren k) {V : Role → Type} {C F : Frame}
    (m : ThinMap C F) (book : StockIndexedCutTree.Full.Graft.Env.Store V C) {r : Role} {s : Signed} (d : Read F r s) :
    StockIndexedCutTree.Full.Graft.Env.pull (StockScopeReady.thinMap R m) (Scope.captureMap R book) (StockScopeReady.readMap R d) =
       StockIndexedCutTree.Full.Graft.Env.pull m book d := by
  unfold StockIndexedCutTree.Full.Graft.Env.pull
  rw [Scope.readParent_map]
  exact Scope.captureMap_read R book (readParent m d)

namespace Smoke

def tag : E := .p 1 0
def A : E := .ap tag .zero
def alias : Role := ⟨[31],[]⟩
def oldPhysical : Role := ⟨[32],[]⟩
def newPhysical : Role := ⟨[33],[]⟩
def row : Row := ⟨alias,pos A⟩
def storage : Frame := [⟨oldPhysical,pos A⟩,⟨newPhysical,pos A⟩]
def g : Env 2 storage [row] := .cons (.neutral (r:=oldPhysical) ⟨0,rfl⟩) .nil
def offer : Value 2 storage (pos A) := .neutral (r:=newPhysical) ⟨1,rfl⟩
def used : Read [row,row] alias (pos A) := ⟨1,rfl⟩
def genuine : ThinMap [row,row] [row,row] := rotate row [row] []
def foil : ThinMap [row,row] [row,row] :=
  .cons (r:=alias) ⟨1,rfl⟩ (.cons (r:=alias) ⟨1,rfl⟩ .nil)

def which : Value 2 storage (pos A) → Option (Role × Nat)
  | .neutral (r:=r) d => some (r,d.slot)
  | _ => none

theorem validAliasedButCrossed :
    which (((.cons offer g : Env 2 storage [row,row]).pull genuine).read used) =
      some (newPhysical,1) ∧
    which (((.cons offer g : Env 2 storage [row,row]).pull foil).read used) =
      some (oldPhysical,0) ∧ sameRoute genuine foil = false := ⟨rfl,rfl,rfl⟩

end Smoke

#print axioms actualCutView
#print axioms actualAndView
#print axioms capturedRebase
#print axioms Smoke.validAliasedButCrossed
#print axioms readNew
#print axioms readOld
#print axioms cutPivot
#print axioms andChild
#print axioms andOtherParent
end StockIndexedCutTree.Full.Graft.Deferred

