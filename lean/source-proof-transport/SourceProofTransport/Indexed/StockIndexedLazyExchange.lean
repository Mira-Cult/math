import SourceProofTransport.Lazy.StockLazyStructuralRun
import SourceProofTransport.Indexed.StockIndexedLazyCustody
set_option autoImplicit false

/-! Actual Class structural dispatch. Unfocus is an ordered permutation
and index one is the adjacent exchange, not an additional Stock head. -/
namespace StockIndexedCutTree.Full.Graft.LazyExchange

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame ThinMap Read bracket)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockTheoryLeafEnvelope (Root nominal moveWith)
open StockLazyShellLocal
open StockLazyRun (Cmd Action Env)
open StockLazyStructuralRun (Side focusInput keepPrefix pullToFront unfocusView next)
open LazyView (dropSlot drop_index front_index)
open LazyStructural (buildView childCursor0)
open Z3Source

def focusSlot (i j : Nat) : Nat :=
  match j with
  | 0 => i
  | j+1 => dropSlot i j

def focusAfter (base i j : Nat) : Nat :=
  if j < base then j else base + focusSlot i (j-base)

theorem front_slots (x : Row) (P D : Frame) (i : Nat) :
    parentIndex (pullToFront x P D) i =
      if i < (x::(P++D)).length then some (focusSlot P.length i) else none := by
  cases i with
  | zero => rfl
  | succ j =>
    change parentIndex (Thin.drop x P D) j =
      if j+1 < (P++D).length+1 then some (dropSlot P.length j) else none
    rw [drop_index]
    simp

theorem keep_slots {C D : Frame} (P : Frame) (m : ThinMap C D) (i : Nat) :
    parentIndex (keepPrefix P m) i =
      if i < P.length then some i else (parentIndex m (i-P.length)).map (P.length+·) := by
  induction P generalizing i with
  | nil =>
    change parentIndex m i = (if i < 0 then _ else (parentIndex m (i-0)).map (0+·))
    cases parentIndex m i <;> simp
  | cons x P ih =>
    cases i with
    | zero =>
      change some 0 = if 0 < P.length+1 then some 0 else _
      simp
    | succ i =>
      change parentIndex (Thin.front x (keepPrefix P m)) i =
        if i+1 < P.length+1 then some (i+1)
        else (parentIndex m ((i+1)-(P.length+1))).map ((P.length+1)+·)
      rw [front_index,ih]
      by_cases near : i < P.length
      · rw [ite_eq_left near,ite_eq_left (Nat.succ_lt_succ near)]
        rfl
      · rw [ite_eq_right near,ite_eq_right (fun h => near (Nat.lt_of_succ_lt_succ h))]
        rw [Nat.succ_sub_succ_eq_sub]
        cases parentIndex m (i-P.length) with
        | none => rfl
        | some j =>
          change some (P.length+j+1) = some (P.length+1+j)
          congr 1
          omega

def focusPrefix {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (side : Side) (i : Nat) (p : Pf) (tag : u.source.cursor.proof = side.orig i p) : Nat :=
  (side.base u.source.cursor (focusInput (tag ▸ u.source.checked)).other).length

structure Law {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (v : View R k F) (base i : Nat) : Prop where
  originalChild : v.h.source.path = u.source.path ++ [0]
  targetChild : v.h.source.cursor.targetPath = u.source.cursor.targetPath ++ [0]
  capture : v.h.source.cursor.binders = u.source.cursor.binders
  exactSlot : ∀ {r : Role} {s : Signed} (d : Read v.canonical r s),
    (readParent v.pull d).slot = focusAfter base i d.slot

theorem unfoldLaw {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (side : Side) (i : Nat) (p : Pf) (tag : u.source.cursor.proof = side.orig i p) :
    Law u (unfocusView u side i p tag) (focusPrefix u side i p tag) i := by
  let z := focusInput (tag ▸ u.source.checked)
  let B := side.base u.source.cursor z.other
  let P := side.body u.source.cursor z.pre
  let M := side.sign u.source.cursor z.formula
  let D := side.rest u.source.cursor z.tail z.other
  have fRoof : bracket F = B++(P++M::D) :=
    u.frame.trans ((congrArg (StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx)
      z.root).trans (by simpa only [List.append_assoc] using side.parentRoof u.source.cursor z.formula z.pre z.tail z.other))
  unfold unfocusView StockLazyStructuralRun.unfocusViewWith
  try dsimp only
  generalize e₀ : splitFrame B (P++M::D) fRoof = shape
  cases shape with
  | mk Bf U j bEq ue =>
    generalize e₁ : splitFrame P (M::D) ue = placed
    cases placed with
    | mk Pf V atP pEq ve =>
      cases V with
      | nil => simp [bracket] at ve
      | cons x Df =>
        have nB : Bf.length = B.length := by simpa [bracket] using congrArg List.length bEq
        have nP : Pf.length = i := by
          have eq : Pf.length = P.length := by simpa [bracket] using congrArg List.length pEq
          have zl : P.length = z.pre.length := by cases side <;> exact List.length_map ..
          exact eq.trans (zl.trans z.position)
        refine ⟨rfl,?_,rfl,?_⟩
        · change _ ++ [0] = _
          rfl
        · intro r s d
          let eq : F = Bf++(Pf++x::Df) := j.trans (congrArg (Bf++·) atP)
          let th : ThinMap F (Bf++x::(Pf++Df)) :=
            Eq.mpr (congrArg (fun os => ThinMap os (Bf++x::(Pf++Df))) eq)
              (keepPrefix Bf (pullToFront x Pf Df))
          change (readParent th d).slot = focusAfter B.length i d.slot
          have h := readParent_index th d
          unfold th at h
          rw [LazyView.castThin_mpr_index eq.symm rfl,keep_slots] at h
          have found := Deferred.readInBounds d
          change d.slot < (Bf++x::(Pf++Df)).length at found
          by_cases pre : d.slot < Bf.length
          · rw [ite_eq_left pre] at h
            have k0 : d.slot < B.length := by rwa [nB] at pre
            rw [focusAfter,ite_eq_left k0]
            exact (Option.some.inj h).symm
          · have valid : d.slot-Bf.length < (x::(Pf++Df)).length := by
              rw [List.length_append] at found
              omega
            rw [ite_eq_right pre,front_slots,ite_eq_left valid,Option.map_some,nB,nP] at h
            have non : ¬ d.slot < B.length := by rwa [nB] at pre
            rw [focusAfter,ite_eq_right non]
            exact (Option.some.inj h).symm

theorem selectedAfterPaint {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {v : View R k F} {b i : Nat} (roles : Law u v b i) (rho : StockScopeReady.Ren k)
    {r : Role} {s : Signed} (d : Read v.canonical r s) :
    let sc : ScopedView R k (StockScopeReady.mapFrame rho F) := ⟨F,v,rho,rfl⟩
    (readParent sc.pull (StockScopeReady.readMap rho d)).slot = focusAfter b i d.slot := by
  exact (LazyView.originalSlot (⟨F,v,rho,rfl⟩ : ScopedView R k (StockScopeReady.mapFrame rho F)) d).trans (roles.exactSlot d)

theorem actualExchange {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {v : View R k F} {b : Nat} (law : Law u v b 1) {r : Role} {s : Signed}
    (a q : Read v.canonical r s) (first : a.slot = b) (nextAt : q.slot = b+1) :
    (readParent v.pull a).slot = b+1 ∧ (readParent v.pull q).slot = b := by
  rw [law.exactSlot,law.exactSlot,first,nextAt]
  simp [focusAfter,focusSlot,dropSlot]


theorem actualUnfocusNext {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : Env R k C F) (hk : 1 < k) (side : Side) (i : Nat)
    (p : Pf) (tag : u.source.cursor.proof = side.orig i p) :
    next hk (.source u env) = .reveal (.pull (unfocusView u side i p tag) env) := by
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  cases side <;> dsimp [Side.orig] at tag <;> cases tag <;> rfl

theorem actualWeakLNext {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : Env R k C F) (hk : 1 < k) (a : Fm) (p : Pf)
    (tag : u.source.cursor.proof = .wkL a p) :
    next hk (.source u env) = .reveal (.pull (LazyStructural.weakenL u a p tag) env) := by
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  dsimp only at tag
  cases tag
  rfl

theorem actualWeakRNext {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : Env R k C F) (hk : 1 < k) (a : Fm) (p : Pf)
    (tag : u.source.cursor.proof = .wkR a p) :
    next hk (.source u env) = .reveal (.pull (LazyStructural.weakenR u a p tag) env) := by
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  dsimp only at tag
  cases tag
  rfl

theorem actualCtrLNext {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : Env R k C F) (hk : 1 < k) (p : Pf)
    (tag : u.source.cursor.proof = .ctrL p) :
    next hk (.source u env) = .reveal (.pull (LazyStructural.contractL u p tag) env) := by
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  dsimp only at tag
  cases tag
  rfl

theorem actualCtrRNext {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : Env R k C F) (hk : 1 < k) (p : Pf)
    (tag : u.source.cursor.proof = .ctrR p) :
    next hk (.source u env) = .reveal (.pull (LazyStructural.contractR u p tag) env) := by
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  dsimp only at tag
  cases tag
  rfl

theorem actualPullNext {R : Root} {k : Nat} {C F : Frame}
    (v : View R k F) (env : Env R k C F) (hk : 1 < k) :
    next hk (.pull v env) = .go (.source v.h (env.pull v.pull)) := rfl

theorem originalReadAfterPull {R : Root} {k : Nat} {C F : Frame}
    {u : Handle R k F} {v : View R k F} {base i : Nat} (law : Law u v base i)
    (g : Env R k C F) {r : Role} {s : Signed} (d : Read v.canonical r s) :
    ∃ old : Read F r s, old.slot = focusAfter base i d.slot ∧
      (g.pull v.pull).read d = g.read old ∧
      v.h.source.path = u.source.path++[0] := by
  exact ⟨readParent v.pull d,law.exactSlot d,LazyCustody.readPull g v.pull d,law.originalChild⟩

#print axioms actualUnfocusNext
#print axioms actualCtrLNext
#print axioms actualCtrRNext
#print axioms originalReadAfterPull
#print axioms unfoldLaw
#print axioms selectedAfterPaint
#print axioms actualExchange
end StockIndexedCutTree.Full.Graft.LazyExchange

