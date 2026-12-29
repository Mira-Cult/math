import SourceProofTransport.Indexed.StockIndexedNestedFresh
set_option autoImplicit false

/-! A finite source-tree invariant only for authentic v2 Env lookups.
Cuts, opaque providers and arbitrary fold coverage are not inferred.
An unvisited tree branch is a recipe, not a receipt. -/
namespace StockIndexedCutTree.Full.Graft.Lookup

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (read_ext parentIndex readParent readParent_index)
open StockReadyAll (Cmd Action Value Env step)
open StockReadyMath (liftRead)
theorem read_lift {k : Nat} {C F : Frame} (g : Env k C F)
    (b : Row) {r s} (d : Read F r s) :
    (g.lift b).read d = (g.read d).lift b := by
  cases g with
  | nil =>
    have bad := d.hit
    simp at bad
  | @cons frame row value rest =>
    cases hd : d.slot with
    | zero =>
      have hit := d.hit
      rw [hd] at hit
      have eq : row = ⟨r,s⟩ := Option.some.inj hit
      cases eq
      have d0 : d = (⟨0,rfl⟩ : Read (⟨r,s⟩::frame) r s) :=
        StockIndexedCutTree.AndGate.read_ext _ _ hd
      rw [d0]
      rfl
    | succ j =>
      have hit := d.hit
      rw [hd] at hit
      let q : Read frame r s := ⟨j,hit⟩
      have d1 : d = liftRead q row := StockIndexedCutTree.AndGate.read_ext _ _ hd
      rw [d1]
      exact read_lift rest b q
termination_by structural g



abbrev Physical (C : Frame) (m : Signed) := Σ origin : Role, Read C origin m

structure Verified {k : Nat} {C F : Frame} (g : Env k C F) where
  get : ∀ {r m}, Read F r m → Physical C m
  exactRead : ∀ {r m} (read : Read F r m), g.read read = .neutral (get read).2

theorem readParent_zero {C F : Frame} {r s}
    (parent : Read C r s) (tail : ThinMap C F) :
    readParent (.cons parent tail) (⟨0,rfl⟩ : Read (⟨r,s⟩::F) r s) = parent := by
  apply read_ext
  have h := readParent_index (.cons parent tail) (⟨0,rfl⟩ : Read (⟨r,s⟩::F) r s)
  exact (Option.some.inj h).symm

theorem readParent_succ {C F : Frame} {r s : _} {a : Role} {b : Signed}
    (parent : Read C a b) (tail : ThinMap C F) (d : Read F r s) :
    readParent (.cons parent tail) (liftRead d ⟨a,b⟩) = readParent tail d := by
  apply read_ext
  have h := readParent_index (.cons parent tail) (liftRead d ⟨a,b⟩)
  change parentIndex tail d.slot = _ at h
  rw [readParent_index tail d] at h
  exact (Option.some.inj h).symm

theorem read_pull {k : Nat} {C F D : Frame} (g : Env k C F) (mp : ThinMap F D)
    {r m} (d : Read D r m) : (g.pull mp).read d = g.read (readParent mp d) := by
  induction mp with
  | nil =>
    have h := d.hit
    simp at h
  | @cons a b tail head rest ih =>
    cases hs : d.slot with
    | zero =>
      have hit := d.hit
      rw [hs] at hit
      have e : (⟨a,b⟩ : Row) = ⟨r,m⟩ := Option.some.inj hit
      have er := congrArg Row.role e
      have em := congrArg Row.sign e
      change a = r at er
      change b = m at em
      subst r
      subst m
      have d0 : d = (⟨0,rfl⟩ : Read (⟨a,b⟩::tail) a b) := read_ext _ _ hs
      rw [d0,readParent_zero]
      rfl
    | succ i =>
      have hit := d.hit
      rw [hs] at hit
      let q : Read tail r m := ⟨i,hit⟩
      have d1 : d = liftRead q ⟨a,b⟩ := read_ext _ _ hs
      rw [d1,readParent_succ]
      exact ih q

def Verified.restrict {k : Nat} {C F D : Frame} {g : Env k C F}
    (v : Verified g) (mp : ThinMap F D) : Verified (g.pull mp) where
  get d := v.get (readParent mp d)
  exactRead d := (read_pull g mp d).trans (v.exactRead (readParent mp d))

def entered {k : Nat} {C F : Frame} (g : Env k C F) (src dst : Role) (s : Signed) :
    Env k (⟨dst,s⟩::C) (⟨src,s⟩::F) :=
  .cons (.neutral ⟨0,rfl⟩) (g.lift ⟨dst,s⟩)

def enterPort {k : Nat} {C F : Frame} {g : Env k C F} (v : Verified g)
    (src dst : Role) (s : Signed) {r t} (read : Read (⟨src,s⟩::F) r t) :
    Physical (⟨dst,s⟩::C) t := by
  cases hs : read.slot with
  | zero =>
    have hit := read.hit
    rw [hs] at hit
    have e : (⟨src,s⟩ : Row) = ⟨r,t⟩ := Option.some.inj hit
    have ts : t = s := (congrArg Row.sign e).symm
    subst t
    exact ⟨dst,⟨0,rfl⟩⟩
  | succ i =>
    have hit := read.hit
    rw [hs] at hit
    exact ⟨(v.get ⟨i,hit⟩).1,liftRead (v.get ⟨i,hit⟩).2 ⟨dst,s⟩⟩

def Verified.enter {k : Nat} {C F : Frame} {g : Env k C F} (v : Verified g)
    (src dst : Role) (s : Signed) : Verified (entered g src dst s) where
  get read := enterPort v src dst s read
  exactRead := by
    intro r t d
    cases hd : d.slot with
    | zero =>
      have h := d.hit
      rw [hd] at h
      have e : (⟨src,s⟩ : Row) = ⟨r,t⟩ := Option.some.inj h
      have rs : src = r := congrArg Row.role e
      have ts : s = t := congrArg Row.sign e
      subst r
      subst t
      have d0 : d = (⟨0,rfl⟩ : Read (⟨src,s⟩::F) src s) := read_ext _ _ hd
      rw [d0]
      rfl
    | succ i =>
      have h := d.hit
      rw [hd] at h
      let below : Read F r t := ⟨i,h⟩
      have e : d = liftRead below ⟨src,s⟩ := read_ext _ _ hd
      rw [e,show (entered g src dst s).read (liftRead below ⟨src,s⟩) =
                ((g.lift ⟨dst,s⟩).read below) from rfl,
          read_lift,v.exactRead below]
      rfl

theorem Verified.fromSeedRead {k : Nat} (F : Frame) {r t} (d : Read F r t) :
    (StockReadyAll.Env.seed (k:=k) F).read d = .neutral d := by
  induction F with
  | nil =>
    have h := d.hit
    simp at h
  | cons row F ih =>
    cases hs : d.slot with
    | zero =>
      have hit := d.hit
      rw [hs] at hit
      have eq : row = ⟨r,t⟩ := Option.some.inj hit
      cases eq
      have d0 : d = (⟨0,rfl⟩ : Read (⟨r,t⟩::F) r t) := read_ext _ _ hs
      rw [d0]
      rfl
    | succ i =>
      have hit := d.hit
      rw [hs] at hit
      let q : Read F r t := ⟨i,hit⟩
      have eq : d = liftRead q row := read_ext _ _ hs
      rw [eq]
      change ((Env.seed F).lift row).read q = _
      rw [read_lift,ih q]
      rfl

def Verified.seed {k : Nat} (F : Frame) : Verified (Env.seed (k:=k) F) where
  get d := ⟨_,d⟩
  exactRead d := fromSeedRead F d

/-- Finite tree of lookup recipes. A branch is not authorized to execute
merely because its recipe is present. Each path supplies only a verified
transport of an already authentic read. -/
inductive Recipe : {C F : Frame} → Env 2 C F → Type where
  | stop {C F : Frame} {g : Env 2 C F} : Recipe g
  | atRead {C F : Frame} {r s} {g : Env 2 C F} : Read F r s → Recipe g
  | thin {C F D : Frame} {g : Env 2 C F} (t : ThinMap F D) :
      Recipe (g.pull t) → Recipe g
  | scope {C F : Frame} {g : Env 2 C F} (src dst : Role) (sig : Signed) :
      Recipe (entered g src dst sig) → Recipe g
  | branch {C F : Frame} {g : Env 2 C F} : Recipe g → Recipe g → Recipe g

inductive Sound : {C F : Frame} → {g : Env 2 C F} → Recipe g → Prop where
  | stop {C F : Frame} {g : Env 2 C F} : Sound (.stop : Recipe g)
  | atRead {C F : Frame} {r s} {g : Env 2 C F} (read : Read F r s)
      (origin : Physical C s) (exactRead : g.read read = .neutral origin.2) :
      Sound (@Recipe.atRead C F r s g read)
  | thin {C F D : Frame} {g : Env 2 C F} (t : ThinMap F D) {tail : Recipe (g.pull t)} :
      Sound tail → Sound (.thin t tail)
  | scope {C F : Frame} {g : Env 2 C F} (src dst : Role) (s : Signed)
      {tail : Recipe (entered g src dst s)} : Sound tail → Sound (.scope src dst s tail)
  | branch {C F : Frame} {g : Env 2 C F} {l r : Recipe g} :
      Sound l → Sound r → Sound (.branch l r)

theorem finite_lookup {C F : Frame} {g : Env 2 C F} (p : Recipe g) (initial : Verified g) :
    Sound p := by
  induction p with
  | stop => exact .stop
  | atRead r => exact .atRead r (initial.get r) (initial.exactRead r)
  | thin m p ih => exact .thin m (ih (initial.restrict m))
  | scope src dst s p ih => exact .scope src dst s (ih (initial.enter src dst s))
  | branch l r ih jh => exact .branch (ih initial) (jh initial)

/-- The verified table for a Thin child is read from precisely the
authentic child command selected by the actual v2 evaluator. -/
theorem realThin {C F D : Frame} {g : Env 2 C F} (initial : Verified g)
    (mp : ThinMap F D) (body : ITree 2 D) :
    ∃ v : Verified (g.pull mp),
      step (.exec (.thin mp body) g) = .go (.exec body (g.pull mp)) ∧
      ∀ {r m} (d : Read D r m), v.get d = initial.get (readParent mp d) :=
  ⟨initial.restrict mp,rfl,fun _ => rfl⟩


/-- Fresh changes nominal spellings but copies only the actual saved
capture. The source introducer and dynamic receiver are separate roles. -/
theorem realFresh {C F : Frame} {r b : Role} {s n : Nat} {a : E} {g : Env 2 C F}
    (initial : Verified g) (principal : Read F r (neg (.all s a)))
    (valid : RichGentzen.bound (bracket F) ≤ n)
    (body : ITree 2 (Scope.FreshFrame F s a n b)) :
    let q := initial.get principal
    let m := RichGentzen.bound (bracket C)
    let dst := StockReadyAll.newRole C q.1 0
    let inserted := neg (E.plug (.p s m) 0 a)
    (∃ v : Verified (entered g b dst inserted),
      step (.play (.family valid (RichGentzen.Internal.room principal.mem valid) body g)
          (g.read principal) (.nil (E.all s a))) =
        .fresh s a m dst q.2 (Nat.le_refl _)
          (.exec (StockScopeReady.rebase body valid (RichGentzen.Internal.room principal.mem valid) m)
            (entered g b dst inserted)) ∧
      v.get (⟨0,rfl⟩ : Read (⟨b,inserted⟩::F) b inserted) =
        ⟨dst,⟨0,rfl⟩⟩) := by
  dsimp only
  refine ⟨initial.enter _ _ _,?_,rfl⟩
  rw [initial.exactRead principal]
  rfl

#print axioms realFresh
#print axioms read_pull
#print axioms finite_lookup
#print axioms realThin
end StockIndexedCutTree.Full.Graft.Lookup

