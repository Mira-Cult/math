import SourceProofTransport.Lazy.StockLazyShellLocal
import SourceProofTransport.Indexed.StockIndexedDeferredRoutes
set_option autoImplicit false

/-! Receipt preservation against the actual source-authored deferred
Class shell, with no inspection of a material child. -/
namespace StockIndexedCutTree.Full.Graft.LazyView

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap)
open StockIndexedCutTree.AndGate (read_ext parentIndex readParent readParent_index)
open StockReadyAll (Value Env Cmd step)
open StockLazyShellLocal
open Scope (captureMap)
open StockTheoryLeafEnvelope (Root)

def sourceReceipt {root : Root} {k : Nat} {C : Frame} {V : Role → Type}
    (v : View root k C) (e : StockIndexedCutTree.Full.Graft.Env.Store V C)
    {r : Role} {s : Signed} (d : Read v.canonical r s) :
    StockIndexedCutTree.Full.Graft.Env.Selected V :=
  ⟨r,e (readParent v.pull d)⟩

theorem scopedParent {root : Root} {k : Nat} {C : Frame} (v : ScopedView root k C)
    {r : Role} {s : Signed} (d : Read v.original.canonical r s) :
    readParent v.pull (StockScopeReady.readMap v.overlay d) =
      Scope.readReframe v.frame (StockScopeReady.readMap v.overlay (readParent v.original.pull d)) := by
  rcases v with ⟨F,child,map,eq⟩
  cases eq
  exact Scope.readParent_map map child.pull d

def scopedReceipt {root : Root} {k : Nat} {C : Frame} {V : Role → Type}
    (v : ScopedView root k C) (e : StockIndexedCutTree.Full.Graft.Env.Store V v.originalFrame)
    {r : Role} {s : Signed} (d : Read v.original.canonical r s) :
    StockIndexedCutTree.Full.Graft.Env.Selected V :=
  ⟨r,Scope.reframe v.frame (captureMap v.overlay e)
    (readParent v.pull (StockScopeReady.readMap v.overlay d))⟩

theorem scopedReceipt_exact {root : Root} {k : Nat} {C : Frame} {V : Role → Type}
    (v : ScopedView root k C) (e : StockIndexedCutTree.Full.Graft.Env.Store V v.originalFrame)
    {r : Role} {s : Signed} (d : Read v.original.canonical r s) :
    scopedReceipt v e d = sourceReceipt v.original e d := by
  unfold scopedReceipt sourceReceipt
  rw [scopedParent,Scope.reframe_read]
  exact congrArg (fun x : V r => (⟨r,x⟩ : StockIndexedCutTree.Full.Graft.Env.Selected V))
    (Scope.captureMap_read v.overlay e (readParent v.original.pull d))

theorem originalSlot {root : Root} {k : Nat} {C : Frame} (v : ScopedView root k C)
    {r : Role} {s : Signed} (d : Read v.original.canonical r s) :
    (readParent v.pull (StockScopeReady.readMap v.overlay d)).slot =
      (readParent v.original.pull d).slot := by
  rw [scopedParent,Scope.readReframe_slot]
  rfl

def install {root : Root} {k : Nat} {C : Frame} (v : ScopedView root k C)
    (p : ITree k v.original.canonical) : ITree k C :=
  .thin v.pull (StockScopeReady.treeMap v.overlay p)

theorem install_normalized_shell {root : Root} {k : Nat} {C : Frame}
    (v : ScopedView root k C) (p : ITree k v.original.canonical) :
    install v p =
      StockScopeReady.transport v.frame (StockScopeReady.treeMap v.overlay (v.original.plug p)) := by
  rcases v with ⟨F,child,map,eq⟩
  cases eq
  rfl

theorem materializeOnce {root : Root} {k : Nat} {C D : Frame}
    (v : ScopedView root k D) (p : ITree k v.original.canonical) (g : Env k C D) :
    step (.exec (install v p) g) =
      .go (.exec (StockScopeReady.treeMap v.overlay p) (g.pull v.pull)) := rfl

theorem materialRead {root : Root} {k : Nat} {C D : Frame}
    (v : ScopedView root k D) (g : Env k C D)
    {r : Role} {s : Signed} (d : Read v.original.canonical r s) :
    (g.pull v.pull).read (StockScopeReady.readMap v.overlay d) =
      g.read (Scope.readReframe v.frame
        (StockScopeReady.readMap v.overlay (readParent v.original.pull d))) := by
  rw [Lookup.read_pull,scopedParent]


theorem rehost_index {C D F : Frame} (f : ∀ {r s}, Read D r s → Read C r s)
    (ix : Nat → Nat) (agree : ∀ {r s} (d : Read D r s), (f d).slot = ix d.slot)
    (m : ThinMap D F) (i : Nat) :
    parentIndex (Thin.rehost f m) i = (parentIndex m i).map ix := by
  induction m generalizing i with
  | nil => rfl
  | cons h t ih =>
    cases i with
    | zero =>
      change some (f h).slot = some (ix h.slot)
      rw [agree]
    | succ i => exact ih i

theorem select_index {C : Frame} (F : Frame) (idx : Nat → Nat)
    (hit : ∀ i < F.length, C[idx i]? = F[i]?) (n : Nat) :
    parentIndex (Thin.select F idx hit) n =
      if n < F.length then some (idx n) else none := by
  induction F generalizing idx n with
  | nil => simp [Thin.select,parentIndex]
  | cons row F ih =>
    cases n with
    | zero => simp [Thin.select,parentIndex]
    | succ i =>
      change parentIndex (Thin.select F (fun n => idx (n+1)) _) i =
        if i+1 < F.length+1 then some (idx (i+1)) else none
      rw [ih]
      simp

theorem front_index {C F : Frame} (x : Row) (m : ThinMap C F) (i : Nat) :
    parentIndex (Thin.front x m) i = (parentIndex m i).map (fun j => j+1) :=
  rehost_index (fun h => StockReadyMath.liftRead h x) _ (fun _ => rfl) m i

def swapSlot : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem swap_index {D : Frame} (x y : Row) {r : Role} {s : Signed}
    (d : Read (y::x::D) r s) : (Thin.swapRead x y d).slot = swapSlot d.slot := by
  rcases d with ⟨i,hit⟩
  rcases i with (_|_|i) <;> rfl

theorem rotate_index (x : Row) (P D : Frame) (i : Nat) :
    parentIndex (Thin.rotate x P D) i =
      if i < (P++x::D).length then some (Deferred.rotateSlot P.length i) else none := by
  induction P generalizing i with
  | nil =>
    have step := select_index (C:=x::D) (x::D) id (fun _ _ => rfl) i
    refine step.trans ?_
    cases i <;> rfl
  | cons y P ih =>
    cases i with
    | zero =>
      change some 1 = if 0 < (y :: (P++x::D)).length then
        some (Deferred.rotateSlot (y::P).length 0) else none
      simp [Deferred.rotateSlot]
    | succ i =>
      change parentIndex (Thin.rehost (Thin.swapRead x y) (Thin.front y (Thin.rotate x P D))) i =
        if i+1 < (y :: (P++x::D)).length then some (Deferred.rotateSlot (y::P).length (i+1)) else none
      rw [rehost_index (fun d => Thin.swapRead x y d) swapSlot (swap_index x y),front_index,ih]
      by_cases ok : i < (P++x::D).length
      · simp only [ite_eq_left ok, List.length_cons, Nat.succ_lt_succ_iff, Option.map_some]
        congr 1
        by_cases low : i < P.length
        · have top : i+1 < P.length+1 := by omega
          simp [Deferred.rotateSlot,low,top,swapSlot]
        · by_cases head : i = P.length
          · subst i
            simp [Deferred.rotateSlot,swapSlot]
          · have iPos : 0 < i := by omega
            have hi : ¬ i+1 < P.length+1 := by omega
            have he : i+1 ≠ P.length+1 := by omega
            rcases i with _|i
            · contradiction
            · simp [Deferred.rotateSlot,low,hi,head,swapSlot]
      · rw [ite_eq_right ok]
        change none = (if i+1 < (P++x::D).length +1 then _ else _)
        rw [ite_eq_right (show ¬ i+1 < (P++x::D).length+1 by omega)]

theorem find_exact {C F : Frame} (m : ThinMap C F) {r : Role} {s : Signed} (d : Read F r s) :
    Thin.find m d = readParent m d := by
  induction m with
  | nil =>
    have h := d.hit
    simp at h
  | @cons a b F h t ih =>
    cases hd : d.slot with
    | zero =>
      have hit := d.hit
      rw [hd] at hit
      have e : (⟨a,b⟩ : Row) = ⟨r,s⟩ := Option.some.inj hit
      have er : a = r := congrArg Row.role e
      have es : b = s := congrArg Row.sign e
      subst r
      subst s
      have d0 : d = (⟨0,rfl⟩ : Read (⟨a,b⟩::F) a b) := read_ext _ _ hd
      rw [d0,Lookup.readParent_zero]
      rfl
    | succ i =>
      have hit := d.hit
      rw [hd] at hit
      let q : Read F r s := ⟨i,hit⟩
      have e : d = StockReadyMath.liftRead q ⟨a,b⟩ := read_ext _ _ hd
      rw [e,Lookup.readParent_succ]
      exact ih q

theorem thenDo_exact {C D F : Frame} (p : ThinMap C D) (q : ThinMap D F)
    {r : Role} {s : Signed} (d : Read F r s) :
    readParent (Thin.thenDo p q) d = readParent p (readParent q d) := by
  unfold Thin.thenDo
  induction q with
  | nil =>
    have h := d.hit
    simp at h
  | @cons a b F h t ih =>
    cases hd : d.slot with
    | zero =>
      have hit := d.hit
      rw [hd] at hit
      have e : (⟨a,b⟩ : Row) = ⟨r,s⟩ := Option.some.inj hit
      have er : a = r := congrArg Row.role e
      have es : b = s := congrArg Row.sign e
      subst r
      subst s
      have d0 : d = (⟨0,rfl⟩ : Read (⟨a,b⟩::F) a b) := read_ext _ _ hd
      rw [d0]
      change readParent (.cons (Thin.find p h) (Thin.rehost (fun d => Thin.find p d) t)) ⟨0,rfl⟩ =
        readParent p (readParent (.cons h t) ⟨0,rfl⟩)
      rw [Lookup.readParent_zero,Lookup.readParent_zero,find_exact]
    | succ i =>
      have hit := d.hit
      rw [hd] at hit
      let tailRead : Read F r s := ⟨i,hit⟩
      have e : d = StockReadyMath.liftRead tailRead ⟨a,b⟩ := read_ext _ _ hd
      rw [e]
      change readParent (.cons (Thin.find p h) (Thin.rehost (fun d => Thin.find p d) t))
          (StockReadyMath.liftRead tailRead _) =
        readParent p (readParent (.cons h t) (StockReadyMath.liftRead tailRead _))
      rw [Lookup.readParent_succ,Lookup.readParent_succ]
      exact ih tailRead

theorem rotate_agrees (x : Row) (P D : Frame) :
    Deferred.sameRoute (Thin.rotate x P D) (Deferred.rotate x P D) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  apply beq_iff_eq.mpr
  rw [rotate_index,Deferred.rotate,Deferred.fromIndex_eval]

theorem genuineCutPivot {k : Nat} {C : Frame} (x : Row) (P D : Frame)
    (g : Env k C (P++D)) (held : Value k C x.sign) :
    ((Env.cons held g).pull (Thin.rotate x P D)).read (Deferred.introduced x P D) = held :=
  Deferred.actualCutView x P D g held _ (rotate_agrees x P D)


def dropSlot (p i : Nat) : Nat := if i < p then i else i+1

theorem drop_index (x : Row) (P D : Frame) (i : Nat) :
    parentIndex (Thin.drop x P D) i =
      if i < (P++D).length then some (dropSlot P.length i) else none := by
  induction P generalizing i with
  | nil =>
    change parentIndex (Thin.front x (Thin.identity D)) i = _
    rw [front_index]
    have hi := select_index (C:=D) D id (fun _ _ => rfl) i
    change parentIndex (Thin.identity D) i = _ at hi
    rw [hi]
    by_cases ok : i < D.length <;> simp [dropSlot,ok]
  | cons y P ih =>
    cases i with
    | zero =>
      change some 0 = if 0 < (y :: (P++D)).length then some (dropSlot (y::P).length 0) else none
      simp [dropSlot]
    | succ i =>
      change parentIndex (Thin.front y (Thin.drop x P D)) i =
        if i+1 < (y :: (P++D)).length then some (dropSlot (y::P).length (i+1)) else none
      rw [front_index,ih]
      by_cases ok : i < (P++D).length
      · rw [ite_eq_left ok]
        rw [ite_eq_left (show i+1 < (y :: (P++D)).length by exact Nat.succ_lt_succ ok)]
        by_cases split : i < P.length
        · have split2 : i+1 < (y::P).length := Nat.succ_lt_succ split
          simp only [Option.map_some,dropSlot,ite_eq_left split,ite_eq_left split2]
        · have split2 : ¬ i+1 < (y::P).length := fun h => split (Nat.lt_of_succ_lt_succ h)
          simp only [Option.map_some,dropSlot,ite_eq_right split,ite_eq_right split2]
      · rw [ite_eq_right ok]
        change none = (if i+1 < (P++D).length+1 then _ else _)
        rw [ite_eq_right (show ¬ i+1 < (P++D).length+1 by omega)]

def moveThin {C D C' D' : Frame} (ce : C = C') (de : D = D') (m : ThinMap C D) :
    ThinMap C' D' := ce ▸ de ▸ m

theorem moveThin_cast {C D C' D' : Frame} (ce : C = C') (de : D = D')
    (e : ThinMap C D = ThinMap C' D') (m : ThinMap C D) :
    e.mp m = moveThin ce de m := by
  cases ce
  cases de
  rfl

theorem castThin_index {C D C' D' : Frame} (ce : C = C') (de : D = D')
    (e : ThinMap C D = ThinMap C' D') (m : ThinMap C D) (i : Nat) :
    parentIndex (e.mp m) i = parentIndex m i := by
  cases ce
  cases de
  rfl

theorem castThin_mpr_index {C D C' D' : Frame} (ce : C = C') (de : D = D')
    (e : ThinMap C' D' = ThinMap C D) (m : ThinMap C D) (i : Nat) :
    parentIndex (e.mpr m) i = parentIndex m i := by
  cases ce
  cases de
  rfl

theorem moveThin_index {C D C' D' : Frame} (ce : C = C') (de : D = D')
    (m : ThinMap C D) (i : Nat) : parentIndex (moveThin ce de m) i = parentIndex m i := by
  cases ce
  cases de
  rfl

def andRoute (x f : Row) (P D : Frame) : ThinMap (x::(P++f::D)) (P++x::D) :=
  Thin.thenDo (Thin.rotate x P (f::D))
    (moveThin (List.append_assoc P [x] (f::D)) (List.append_assoc P [x] D)
      (Thin.drop f (P++[x]) D))

theorem andRoute_slot (x f : Row) (P D : Frame) {r : Role} {s : Signed}
    (d : Read (P++x::D) r s) :
    (readParent (andRoute x f P D) d).slot = Deferred.branchSlot P.length d.slot := by
  let move := moveThin (List.append_assoc P [x] (f::D)) (List.append_assoc P [x] D)
    (Thin.drop f (P++[x]) D)
  have drop : (readParent move d).slot = dropSlot (P.length+1) d.slot := by
    have eq := readParent_index move d
    rw [moveThin_index,drop_index] at eq
    have bounds : d.slot < ((P++[x])++D).length := by
      rw [List.append_assoc]
      exact Deferred.readInBounds d
    rw [ite_eq_left bounds] at eq
    simpa using (Option.some.inj eq).symm
  have rot := readParent_index (Thin.rotate x P (f::D)) (readParent move d)
  have mid : (readParent move d).slot < (P++x::f::D).length :=
    Deferred.readInBounds (readParent move d)
  rw [rotate_index,ite_eq_left mid,drop] at rot
  change (readParent (Thin.thenDo (Thin.rotate x P (f::D)) move) d).slot = _
  rw [thenDo_exact,← Option.some.inj rot]
  by_cases less : d.slot < P.length
  · have lessS : d.slot < P.length+1 := by omega
    have ne : d.slot ≠ P.length := by omega
    simp [dropSlot,Deferred.rotateSlot,Deferred.branchSlot,less,lessS,ne]
  · by_cases mid : d.slot = P.length
    · rw [mid]
      simp [dropSlot,Deferred.rotateSlot,Deferred.branchSlot]
    · have over : ¬ d.slot < P.length+1 := by omega
      have after : ¬ d.slot+1 < P.length := by omega
      have ne : d.slot+1 ≠ P.length := by omega
      simp [dropSlot,Deferred.rotateSlot,Deferred.branchSlot,over,after,ne,mid]

theorem genuineAndField {k : Nat} {C : Frame} (x f : Row) (P D : Frame)
    (g : Env k C (P++f::D)) (held : Value k C x.sign) :
    ((Env.cons held g).pull (andRoute x f P D)).read (Deferred.introduced x P D) = held := by
  apply Deferred.readNew
  have physical := readParent_index (andRoute x f P D) (Deferred.introduced x P D)
  unfold Deferred.exactRoute
  rw [physical,andRoute_slot]
  simp [Deferred.branchSlot,Deferred.introduced]

theorem genuineAndRest {k : Nat} {C : Frame} (x f : Row) (P D : Frame)
    (g : Env k C (P++f::D)) (held : Value k C x.sign)
    {r : Role} {s : Signed} (d : Read (P++x::D) r s) (old : Read (P++f::D) r s)
    (unchanged : old.slot = d.slot) (notField : d.slot ≠ P.length) :
    ((Env.cons held g).pull (andRoute x f P D)).read d = g.read old := by
  apply Deferred.readOld
  unfold Deferred.exactRoute
  rw [readParent_index,andRoute_slot,unchanged]
  simp [Deferred.branchSlot,notField]


def BranchAt {R : Root} {k : Nat} {F : Frame} {x : Row}
    (parent : StockLazyShellLocal.Origin R) (arm : Nat) (v : View R k (x::F)) : Prop :=
  ∃ d : Read v.canonical x.role x.sign,
    v.h.source.path = parent.path ++ [arm] ∧
    v.h.source.cursor.targetPath = parent.cursor.targetPath ++ [arm,0] ∧
    v.h.source.cursor.binders = parent.cursor.binders ∧
    readParent v.pull d = Deferred.newest x

def BothPorts {R : Root} {k : Nat} {F : Frame} (parent : StockLazyShellLocal.Origin R) :
    Shell R k F → Prop
  | .cut _ _ _ _ L Q | .andF _ _ _ _ _ L Q =>
    BranchAt parent 0 L ∧ BranchAt parent 1 Q

theorem BranchAt.selected {R : Root} {k : Nat} {C F : Frame} {x : Row}
    {parent : StockLazyShellLocal.Origin R} {i : Nat}
    {v : View R k (x::F)} (port : BranchAt parent i v)
    (g : Env k C F) (held : Value k C x.sign) :
    ∃ d : Read v.canonical x.role x.sign,
      ((Env.cons held g).pull v.pull).read d = held := by
  obtain ⟨d,_,_,_,exactPort⟩ := port
  refine ⟨d,?_⟩
  rw [Lookup.read_pull,exactPort]
  cases x
  rfl

theorem BranchAt.scoped {R : Root} {k : Nat} {F : Frame} {x : Row}
    {parent : StockLazyShellLocal.Origin R} {i : Nat}
    {v : View R k (x::F)} (port : BranchAt parent i v)
    (rho : StockScopeReady.Ren k) {V : Role → Type}
    (book : StockIndexedCutTree.Full.Graft.Env.Store V (x::F)) :
    ∃ d : Read v.canonical x.role x.sign,
      scopedReceipt (⟨_,v,rho,rfl⟩ : ScopedView R k (StockScopeReady.mapFrame rho (x::F)))
        book d = ⟨x.role,book (Deferred.newest x)⟩ := by
  obtain ⟨d,_,_,_,exactPort⟩ := port
  refine ⟨d,?_⟩
  rw [scopedReceipt_exact]
  unfold sourceReceipt
  rw [exactPort]

theorem rotate_principal (x : Row) (P D : Frame) :
    readParent (Thin.rotate x P D) (Deferred.introduced x P D) = Deferred.newest x := by
  apply read_ext
  have eq := readParent_index (Thin.rotate x P D) (Deferred.introduced x P D)
  rw [rotate_index,ite_eq_left (Deferred.readInBounds (Deferred.introduced x P D))] at eq
  have j := (Option.some.inj eq).symm
  simpa [Deferred.introduced,Deferred.rotateSlot,Deferred.newest] using j

theorem and_principal (x f : Row) (P D : Frame) :
    readParent (andRoute x f P D) (Deferred.introduced x P D) = Deferred.newest x := by
  apply read_ext
  rw [andRoute_slot]
  simp [Deferred.introduced,Deferred.branchSlot,Deferred.newest]

open Z3Source (Pf Fm)

theorem revealCut_ports {root : Root} {k : Nat} {G P D : Frame}
    (u : Handle root k (G++P++D)) (a : Fm) (L R : Pf)
    (tag : u.source.cursor.proof = .cut a L R)
    (I : CutInput u.source.cursor.ctx a L R u.source.header)
    (l r : Role)
    (formOK : (form (StockTheoryLeafEnvelope.nominal u.source.cursor.binders) a).kind k [] = some .fm)
    (gEq : StockIndexedCutTree.bracket G = sideG u.source.cursor)
    (pEq : StockIndexedCutTree.bracket P = sideL u.source.cursor I.ant)
    (dEq : StockIndexedCutTree.bracket D = sideR u.source.cursor I.suc) :
    BothPorts u.source (revealCut u a L R tag I l r formOK gEq pEq dEq) := by
  let A := form (StockTheoryLeafEnvelope.nominal u.source.cursor.binders) a
  let lx : Row := ⟨l,neg A⟩
  let rx : Row := ⟨r,pos A⟩
  refine ⟨⟨Deferred.introduced lx (G++P) D,rfl,by exact List.append_assoc _ [0] [0],rfl,rotate_principal lx (G++P) D⟩,
    ⟨Deferred.introduced rx G (P++D),rfl,by exact List.append_assoc _ [1] [0],rfl,?_⟩⟩
  apply read_ext
  let p0 : ThinMap (rx::(G++P++D)) (G++rx::(P++D)) := by
    simpa only [List.append_assoc] using Thin.rotate rx G (P++D)
  change (readParent p0 (Deferred.introduced rx G (P++D))).slot = 0
  have j := readParent_index p0 (Deferred.introduced rx G (P++D))
  change parentIndex p0 G.length = _ at j
  unfold p0 at j
  rw [castThin_mpr_index (congrArg (List.cons rx) (List.append_assoc G P D).symm) rfl] at j
  have exactOld := readParent_index (Thin.rotate rx G (P++D)) (Deferred.introduced rx G (P++D))
  change parentIndex (Thin.rotate rx G (P++D)) G.length = _ at exactOld
  exact (Option.some.inj (j.symm.trans exactOld)).trans (congrArg Read.slot (rotate_principal rx G (P++D)))

theorem revealAnd_ports {root : Root} {k : Nat} {P D : Frame} {focus : Role}
    {A B : E} (u : Handle root k (P++⟨focus,neg (E.conj A B)⟩::D))
    (L R : Pf) (tag : u.source.cursor.proof = .andR L R)
    (I : AndInput u.source.cursor.ctx L R u.source.header)
    (l r : Role)
    (aEq : A = form (StockTheoryLeafEnvelope.nominal u.source.cursor.binders) I.lhs)
    (bEq : B = form (StockTheoryLeafEnvelope.nominal u.source.cursor.binders) I.rhs)
    (pEq : StockIndexedCutTree.bracket P = sideG u.source.cursor ++ sideL u.source.cursor I.ant)
    (dEq : StockIndexedCutTree.bracket D = sideR u.source.cursor I.suc) :
    BothPorts u.source (revealAnd u L R tag I l r aEq bEq pEq dEq) := by
  let f : Row := ⟨focus,neg (.conj A B)⟩
  let lx : Row := ⟨l,neg A⟩
  let rx : Row := ⟨r,neg B⟩
  refine ⟨⟨Deferred.introduced lx P D,rfl,by exact List.append_assoc _ [0] [0],rfl,?_⟩,
    ⟨Deferred.introduced rx P D,rfl,by exact List.append_assoc _ [1] [0],rfl,?_⟩⟩
  · let p0 : ThinMap (P++lx::f::D) (P++lx::D) := by
      simpa only [List.append_assoc,List.singleton_append] using Thin.drop f (P++[lx]) D
    change readParent (Thin.thenDo (Thin.rotate lx P (f::D)) p0) (Deferred.introduced lx P D) = _
    unfold p0
    rw [moveThin_cast (List.append_assoc P [lx] (f::D)) (List.append_assoc P [lx] D)]
    exact and_principal lx f P D
  · let p0 : ThinMap (P++rx::f::D) (P++rx::D) := by
      simpa only [List.append_assoc,List.singleton_append] using Thin.drop f (P++[rx]) D
    change readParent (Thin.thenDo (Thin.rotate rx P (f::D)) p0) (Deferred.introduced rx P D) = _
    unfold p0
    rw [moveThin_cast (List.append_assoc P [rx] (f::D)) (List.append_assoc P [rx] D)]
    exact and_principal rx f P D


theorem castBoth {R : Root} {k : Nat} {C D : Frame}
    (parent : Origin R) (e : C = D) (shell : Shell R k C) (good : BothPorts parent shell) :
    BothPorts parent (e ▸ shell) := by
  cases e
  exact good

theorem revealCutHeader_ports {root : Root} {k : Nat} {F : Frame} (u : Handle root k F)
    (a : Fm) (L R : Pf) (tag : u.source.cursor.proof = .cut a L R)
    (I : CutInput u.source.cursor.ctx a L R u.source.header) (hk : 1 < k) :
    BothPorts u.source (revealCutHeader u a L R tag I hk) := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealCutHeader
  dsimp only
  have h0 : bracket F = sideG s.cursor ++ (sideL s.cursor I.ant ++ sideR s.cursor I.suc) :=
    frame.trans ((congrArg (StockNominalShells.bracket
      (StockTheoryLeafEnvelope.nominal s.cursor.binders) s.cursor.ctx) I.root).trans
      (by simp only [StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc]))
  generalize e0 : splitFrame (sideG s.cursor) (sideL s.cursor I.ant ++ sideR s.cursor I.suc) h0 = w
  cases w with
  | mk G M join gEq mEq =>
    generalize e1 : splitFrame (sideL s.cursor I.ant) (sideR s.cursor I.suc) mEq = next
    cases next with
    | mk P D rest pEq dEq =>
      cases rest
      apply castBoth
      exact revealCut_ports _ a L R tag I _ _ _ gEq pEq dEq

theorem revealAndHeader_ports {root : Root} {k : Nat} {F : Frame} (u : Handle root k F)
    (L R : Pf) (tag : u.source.cursor.proof = .andR L R)
    (I : AndInput u.source.cursor.ctx L R u.source.header) :
    BothPorts u.source (revealAndHeader u L R tag I) := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealAndHeader
  dsimp only
  let A := form (StockTheoryLeafEnvelope.nominal s.cursor.binders) I.lhs
  let B := form (StockTheoryLeafEnvelope.nominal s.cursor.binders) I.rhs
  have warm : bracket F = (sideG s.cursor ++ sideL s.cursor I.ant) ++
      neg (E.conj A B) :: sideR s.cursor I.suc :=
    frame.trans (congrArg (StockNominalShells.bracket
      (StockTheoryLeafEnvelope.nominal s.cursor.binders) s.cursor.ctx) I.root)
  generalize e0 : splitFrame (sideG s.cursor ++ sideL s.cursor I.ant)
    (neg (E.conj A B) :: sideR s.cursor I.suc) warm = w
  cases w with
  | mk P M join pEq mEq =>
    cases M with
    | nil => simp [StockIndexedCutTree.bracket] at mEq
    | cons f D =>
      cases f with
      | mk role printed =>
        simp only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] at mEq
        cases mEq with
        | intro h dEq =>
          apply castBoth
          exact revealAnd_ports _ L R tag I _ _ rfl rfl pEq dEq

theorem actualReveal_ports {root : Root} {k : Nat} {F : Frame} {u : Handle root k F}
    (h : HeadCache u) (bound : 1 < k) : BothPorts u.source (reveal h bound) := by
  cases h with
  | cut a L R tag I => exact revealCutHeader_ports u a L R tag I bound
  | andR L R tag I => exact revealAndHeader_ports u L R tag I


namespace Fixture

open StockLazyShellLocal.Smoke (andRoot andActual andRole ea leftHeld leftFrame
  leftBooked leftPending)

def choose {R : Root} {k : Nat} {F : Frame} (which : Bool) :
    Shell R k F → Option (Σ x : Row, View R k (x::F))
  | .andF a b l r _ L Q =>
    if which then some ⟨⟨r,neg b⟩,Q⟩ else some ⟨⟨l,neg a⟩,L⟩
  | _ => none

def actualLeftView : View andRoot 2 (StockLazyShellLocal.Smoke.leftFrame ++
    [⟨andRole,neg (.conj ea ea)⟩]) :=
  ⟨leftFrame,leftHeld,.cons ⟨0,rfl⟩ .nil⟩

theorem actualLeftChosen : choose false andActual =
    some ⟨⟨edgeRole [] [⟨andRole,neg (.conj ea ea)⟩] 0,neg ea⟩,actualLeftView⟩ := rfl

theorem unknownArmFails : ((choose true andActual).map (fun site =>
    site.2.h.source.path == [0])) = some false := rfl

def stored := leftBooked.serveNat leftPending

def scopedLeft : ScopedView andRoot 2 (StockLazyShellLocal.Smoke.leftFrame ++
    [⟨andRole,neg (.conj ea ea)⟩]) :=
  ⟨_,actualLeftView,[],StockScopeReady.frame_empty _⟩

theorem actualSelectedMaterial :
    stored.code.erase = stored.reply.proof ∧
    stored.reply.proof.audit 2 (StockIndexedCutTree.bracket leftFrame) = true ∧
    step (.exec (install scopedLeft stored.code) (Env.seed _)) =
      .go (.exec (StockScopeReady.treeMap scopedLeft.overlay stored.code)
        ((Env.seed _).pull scopedLeft.pull)) :=
  ⟨(leftBooked.serveNat_exact leftPending).1,
   (leftBooked.serveNat_exact leftPending).2,
   materializeOnce scopedLeft stored.code (Env.seed _)⟩

#print axioms actualLeftChosen
#print axioms unknownArmFails
#print axioms actualSelectedMaterial
end Fixture

#print axioms actualReveal_ports
#print axioms BranchAt.selected
#print axioms BranchAt.scoped
#print axioms revealCut_ports
#print axioms revealAnd_ports
#print axioms genuineAndField
#print axioms genuineAndRest
#print axioms rotate_agrees
#print axioms genuineCutPivot
#print axioms thenDo_exact
#print axioms scopedReceipt_exact
#print axioms originalSlot
#print axioms install_normalized_shell
#print axioms materializeOnce
#print axioms materialRead
end StockIndexedCutTree.Full.Graft.LazyView

