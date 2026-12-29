import SourceProofTransport.Indexed.StockIndexedLazyView
set_option autoImplicit false

/-! Weakening and contraction of still-deferred source children.
Contraction retains two lexical seats but deliberately shares the one
actual read. It does not duplicate a dynamic permission. -/
namespace StockIndexedCutTree.Full.Graft.LazyStructural

open RichGentzen RichGentzen.Signed
open Z3Source
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (read_ext parentIndex readParent readParent_index)
open StockReadyAll (Value Env Cmd step)
open StockLazyShellLocal
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal)
open LazyView (dropSlot drop_index)

def duplicateSlot (p i : Nat) : Nat := if i ≤ p then i else i-1

theorem duplicateHit (x : Row) (P D : Frame) (i : Nat) (row : Row)
    (h : (P++x::x::D)[i]? = some row) : (P++x::D)[duplicateSlot P.length i]? = some row := by
  by_cases early : i < P.length
  · rw [duplicateSlot,ite_eq_left (Nat.le_of_lt early),List.getElem?_append_left early]
    rw [List.getElem?_append_left early] at h
    exact h
  · by_cases pivot : i = P.length
    · subst i
      simp [duplicateSlot] at h ⊢
      exact h
    · have gt : P.length < i := by omega
      rw [duplicateSlot,ite_eq_right (by omega : ¬i ≤ P.length)]
      have atLeft : P.length ≤ i-1 := by omega
      have atRight : P.length ≤ i := by omega
      rw [List.getElem?_append_right atLeft]
      rw [List.getElem?_append_right atRight] at h
      have step : i-P.length = ((i-1)-P.length)+1 := by omega
      rw [step] at h
      exact h

def duplicate (x : Row) (P D : Frame) : ThinMap (P++x::D) (P++x::x::D) :=
  Deferred.fromIndex _ (duplicateSlot P.length) (duplicateHit x P D)

theorem duplicate_index (x : Row) (P D : Frame) (i : Nat) :
    parentIndex (duplicate x P D) i =
      if i < (P++x::x::D).length then some (duplicateSlot P.length i) else none :=
  Deferred.fromIndex_eval _ _ _ _

theorem aliasFirst {x : Row} {P D : Frame} :
    readParent (duplicate x P D) (Deferred.introduced x P (x::D)) =
      Deferred.introduced x P D := by
  apply read_ext
  let r := Deferred.introduced x P (x::D)
  have h := readParent_index (duplicate x P D) r
  rw [duplicate_index,ite_eq_left (Deferred.readInBounds r)] at h
  exact (Option.some.inj h).symm.trans (by simp [r,Deferred.introduced,duplicateSlot])

def second (x : Row) (P D : Frame) : Read (P++x::x::D) x.role x.sign :=
  ⟨P.length+1,by simp⟩

theorem aliasSecond {x : Row} {P D : Frame} :
    readParent (duplicate x P D) (second x P D) = Deferred.introduced x P D := by
  apply read_ext
  let r := second x P D
  have h := readParent_index (duplicate x P D) r
  rw [duplicate_index,ite_eq_left (Deferred.readInBounds r)] at h
  exact (Option.some.inj h).symm.trans (by simp [r,second,Deferred.introduced,duplicateSlot])

theorem contraction_share {k : Nat} {C : Frame} (x : Row) (P D : Frame)
    (g : Env k C (P++x::D)) :
    (g.pull (duplicate x P D)).read (Deferred.introduced x P (x::D)) =
      g.read (Deferred.introduced x P D) ∧
    (g.pull (duplicate x P D)).read (second x P D) =
      g.read (Deferred.introduced x P D) ∧
    (Deferred.introduced x P (x::D)).slot ≠ (second x P D).slot := by
  rw [Lookup.read_pull,Lookup.read_pull,aliasFirst,aliasSecond]
  simp [Deferred.introduced,second]

theorem weaken_missing {x : Row} {P D : Frame} {r : Role} {s : Signed}
    (d : Read (P++D) r s) :
    (readParent (Thin.drop x P D) d).slot ≠ P.length := by
  have eq := readParent_index (Thin.drop x P D) d
  rw [drop_index,ite_eq_left (Deferred.readInBounds d)] at eq
  rw [← Option.some.inj eq]
  unfold dropSlot
  split <;> omega

/-- A true source rule provides this one root-preserving child slot;
source path, target stencil and binder capture are independent coordinates. -/
def childCursor0 (c : Cursor) (p : Pf) : Cursor :=
  ⟨c.ctx,c.sourcePath++[0],c.targetPath++[0],p,c.binders⟩

def buildView {R : Root} {k : Nat} {F D : Frame} (u : Handle R k F)
    (p : Pf) (q : Seq)
    (hop : moveWith (fun _ => some u.source.header) u.source.cursor 0 =
      some (childCursor0 u.source.cursor p))
    (inferred : infer u.source.cursor.ctx p = some q)
    (route : ThinMap F D)
    (goal : bracket D = StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q) :
    View R k F :=
  ⟨D,u.child 0 _ hop q inferred u.height goal (wellPull route u.sorted),route⟩

theorem view_origin {R : Root} {k : Nat} {F D : Frame} (u : Handle R k F)
    (p : Pf) (q : Seq) (hop) (inferred) (route : ThinMap F D) (goal) :
    let child := buildView u p q hop inferred route goal
    child.h.source.path = u.source.path++[0] ∧
    child.h.source.cursor.targetPath = u.source.cursor.targetPath++[0] ∧
    child.h.source.cursor.binders = u.source.cursor.binders ∧
    child.pull = route :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Generalized future materialization of the exact source-derived view.
The original read law is proved without a Tree; the supplied actual
child is only used at this later evaluator edge. -/
theorem materializeView {R : Root} {k : Nat} {C F : Frame} (v : View R k F)
    (g : Env k C F) (body : ITree k v.canonical) :
    step (.exec (v.plug body) g) = .go (.exec body (g.pull v.pull)) := rfl


inductive Shift where
  | weaken
  | contract

def childBracket (mode : Shift) (P : Br) (m : Signed) (D : Br) : Br :=
  match mode with
  | .weaken => P++D
  | .contract => P++m::m::D

def shiftFrom {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (mode : Shift) (P : Br) (m : Signed) (D : Br)
    (actual : bracket F = P++m::D)
    (p : Pf) (q : Seq)
    (hop : moveWith (fun _ => some u.source.header) u.source.cursor 0 =
      some (childCursor0 u.source.cursor p))
    (inferred : infer u.source.cursor.ctx p = some q)
    (child : StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q =
      childBracket mode P m D) : View R k F := by
  obtain ⟨front,tail,joined,pre,post⟩ := splitFrame P (m::D) actual
  cases tail with
  | nil => simp [bracket] at post
  | cons hit rest =>
    have address : hit.sign = m ∧ bracket rest = D := by
      simpa only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] using post
    cases mode with
    | weaken =>
      let thin : ThinMap F (front++rest) := LazyView.moveThin joined.symm rfl (Thin.drop hit front rest)
      exact buildView u p q hop inferred thin (by
        change bracket (front++rest) = _
        rw [child,bracketApp,pre,address.2]
        rfl)
    | contract =>
      let thin : ThinMap F (front++hit::hit::rest) := LazyView.moveThin joined.symm rfl
        (duplicate hit front rest)
      exact buildView u p q hop inferred thin (by
        rw [child,bracketApp,pre]
        change (P++hit.sign::hit.sign::bracket rest) = _
        rw [address.1,address.2]
        rfl)

def weakenL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkL a p) : View R k F := by
  have src := u.source.checked
  rw [tag] at src
  by_cases wa : a.wf u.source.cursor.ctx = true
  · cases h : infer u.source.cursor.ctx p with
    | none => simp [infer,wa,h] at src
    | some q =>
      have shape : (⟨a::q.ant,q.suc⟩ : Seq) = u.source.header := by
        simpa [infer,wa,h] using src
      let yes := pos (form (nominal u.source.cursor.binders) a)
      have cached : bracket F = sideG u.source.cursor ++ yes ::
          (sideL u.source.cursor q.ant ++ sideR u.source.cursor q.suc) := by
        rw [u.frame,hdr,← shape]
        simp only [StockNominalShells.bracket,sideG,sideL,sideR,yes,List.map_cons,List.append_assoc] <;> rfl
      exact shiftFrom u .weaken (sideG u.source.cursor) yes
        (sideL u.source.cursor q.ant ++ sideR u.source.cursor q.suc) cached p q
        (by simp [moveWith,tag,childCursor0]) h
        (by simp only [childBracket,StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc])
  · simp [infer,wa] at src

def weakenR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkR a p) : View R k F := by
  have src := u.source.checked
  rw [tag] at src
  by_cases wa : a.wf u.source.cursor.ctx = true
  · cases h : infer u.source.cursor.ctx p with
    | none => simp [infer,wa,h] at src
    | some q =>
      have shape : (⟨q.ant,a::q.suc⟩ : Seq) = u.source.header := by
        simpa [infer,wa,h] using src
      let yes := neg (form (nominal u.source.cursor.binders) a)
      have cached : bracket F = (sideG u.source.cursor ++ sideL u.source.cursor q.ant) ++ yes ::
          sideR u.source.cursor q.suc := by
        rw [u.frame,hdr,← shape]
        simp only [StockNominalShells.bracket,sideG,sideL,sideR,yes,List.map_cons,List.append_assoc]
      exact shiftFrom u .weaken (sideG u.source.cursor ++ sideL u.source.cursor q.ant)
        yes (sideR u.source.cursor q.suc) cached p q
        (by simp [moveWith,tag,childCursor0]) h
        (by simp only [childBracket,StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc])
  · simp [infer,wa] at src

def contractL {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : Pf) (tag : u.source.cursor.proof = .ctrL p) : View R k F := by
  have src := u.source.checked
  rw [tag] at src
  cases h : infer u.source.cursor.ctx p with
  | none => simp [infer,h] at src
  | some q =>
    cases q with
    | mk ant suc =>
      cases ant with
      | nil => simp [infer,h] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,h] at src
        | cons b rest =>
          by_cases e : a = b
          · have shape : (⟨a::rest,suc⟩ : Seq) = u.source.header := by
              simpa [infer,h,e] using src
            subst b
            let yes := pos (form (nominal u.source.cursor.binders) a)
            have cached : bracket F = sideG u.source.cursor ++ yes ::
                (sideL u.source.cursor rest ++ sideR u.source.cursor suc) := by
              rw [u.frame,hdr,← shape]
              simp only [StockNominalShells.bracket,sideG,sideL,sideR,yes,List.map_cons,List.append_assoc] <;> rfl
            exact shiftFrom u .contract (sideG u.source.cursor) yes
              (sideL u.source.cursor rest ++ sideR u.source.cursor suc) cached p ⟨a::a::rest,suc⟩
              (by simp [moveWith,tag,childCursor0]) h
              (by simp only [childBracket,StockNominalShells.bracket,sideG,sideL,sideR,yes,
                List.map_cons,List.append_assoc] <;> rfl)
          · simp [infer,h,e] at src

def contractR {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : Pf) (tag : u.source.cursor.proof = .ctrR p) : View R k F := by
  have src := u.source.checked
  rw [tag] at src
  cases h : infer u.source.cursor.ctx p with
  | none => simp [infer,h] at src
  | some q =>
    cases q with
    | mk ant suc =>
      cases suc with
      | nil => simp [infer,h] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,h] at src
        | cons b rest =>
          by_cases e : a = b
          · have shape : (⟨ant,a::rest⟩ : Seq) = u.source.header := by
              simpa [infer,h,e] using src
            subst b
            let yes := neg (form (nominal u.source.cursor.binders) a)
            have cached : bracket F = (sideG u.source.cursor ++ sideL u.source.cursor ant) ++ yes ::
                sideR u.source.cursor rest := by
              rw [u.frame,hdr,← shape]
              simp only [StockNominalShells.bracket,sideG,sideL,sideR,yes,List.map_cons,List.append_assoc]
            exact shiftFrom u .contract (sideG u.source.cursor ++ sideL u.source.cursor ant) yes
              (sideR u.source.cursor rest) cached p ⟨ant,a::a::rest⟩
              (by simp [moveWith,tag,childCursor0]) h
              (by simp only [childBracket,StockNominalShells.bracket,sideG,sideL,sideR,yes,
                List.map_cons,List.append_assoc])
          · simp [infer,h,e] at src


def shiftSlot (mode : Shift) (n i : Nat) : Nat :=
  match mode with
  | .weaken => dropSlot n i
  | .contract => duplicateSlot n i

structure ShiftLaw {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (mode : Shift) (authoredPrefix : Br) (v : View R k F) : Prop where
  childPath : v.h.source.path = u.source.path++[0]
  stencil : v.h.source.cursor.targetPath = u.source.cursor.targetPath++[0]
  scopeKept : v.h.source.cursor.binders = u.source.cursor.binders
  positions : ∀ i, parentIndex v.pull i =
    if i < v.canonical.length then some (shiftSlot mode authoredPrefix.length i) else none

theorem shiftFrom_correct {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (mode : Shift) (P : Br) (m : Signed) (D : Br)
    (actual : bracket F = P++m::D)
    (p : Pf) (q : Seq) (hop) (inferred) (child) :
    ShiftLaw u mode P (shiftFrom u mode P m D actual p q hop inferred child) := by
  unfold shiftFrom
  generalize hs : splitFrame P (m::D) actual = t
  cases t with
  | mk front tail joined pre post =>
    cases tail with
    | nil => simp [bracket] at post
    | cons focus rest =>
      have len : front.length = P.length := by
        have h := congrArg List.length pre
        simpa [bracket] using h
      cases mode with
      | weaken =>
        refine ⟨rfl,rfl,rfl,?_⟩
        intro i
        change parentIndex (LazyView.moveThin _ rfl (Thin.drop focus front rest)) i =
          if i < (front++rest).length then some (dropSlot P.length i) else none
        rw [LazyView.moveThin_index,drop_index,len]
      | contract =>
        refine ⟨rfl,rfl,rfl,?_⟩
        intro i
        change parentIndex (LazyView.moveThin _ rfl (duplicate focus front rest)) i =
          if i < (front++focus::focus::rest).length then some (duplicateSlot P.length i) else none
        rw [LazyView.moveThin_index,duplicate_index,len]

theorem ShiftLaw.exactRead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {mode : Shift} {P : Br} {v : View R k F} (law : ShiftLaw u mode P v)
    (g : Env k C F) {r : Role} {s : Signed} (q : Read v.canonical r s) :
    ∃ actual : Read F r s, actual.slot = shiftSlot mode P.length q.slot ∧
      (g.pull v.pull).read q = g.read actual := by
  refine ⟨readParent v.pull q,?_,Lookup.read_pull g v.pull q⟩
  have h := readParent_index v.pull q
  rw [law.positions,ite_eq_left (Deferred.readInBounds q)] at h
  exact (Option.some.inj h).symm

theorem ShiftLaw.rebasedRead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {mode : Shift} {P : Br} {v : View R k F} (law : ShiftLaw u mode P v)
    (rho : StockScopeReady.Ren k) (g : Env k C (StockScopeReady.mapFrame rho F))
    {r : Role} {s : Signed} (q : Read v.canonical r s) :
    let v' : ScopedView R k (StockScopeReady.mapFrame rho F) := ⟨F,v,rho,rfl⟩
    ∃ actual : Read (StockScopeReady.mapFrame rho F) r (StockScopeReady.mapSign rho s),
      actual.slot = shiftSlot mode P.length q.slot ∧
      (g.pull v'.pull).read (StockScopeReady.readMap rho q) = g.read actual := by
  refine ⟨StockScopeReady.readMap rho (readParent v.pull q),?_,?_⟩
  · have h := readParent_index v.pull q
    rw [law.positions,ite_eq_left (Deferred.readInBounds q)] at h
    exact (Option.some.inj h).symm
  · exact LazyView.materialRead ⟨F,v,rho,rfl⟩ g q

#print axioms shiftFrom_correct
#print axioms ShiftLaw.exactRead
#print axioms ShiftLaw.rebasedRead
#print axioms weakenL
#print axioms weakenR
#print axioms contractL
#print axioms contractR
#print axioms contraction_share
#print axioms weaken_missing
#print axioms view_origin
#print axioms materializeView
end StockIndexedCutTree.Full.Graft.LazyStructural

