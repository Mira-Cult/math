import GuardedSequentEditor.Interaction.Command

set_option warningAsError true

namespace StockLazyUnifiedPlay
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq newRole betaHead)
open StockLazyUnifiedCell StockLazyUnifiedCommand

universe u

/-- Neither operation is a material request: both reindex delayed
typed code using the exact actual eigen/witness scope. -/
structure ScopeOps (Code : Frame → Type u) (k : Nat) where
  rebase : ∀ {F : Frame} {s old : Nat} {a : E} {r : Role},
    Code (⟨r,neg (E.plug (.p s old) 0 a)⟩::F) → bound (bracket F) ≤ old → a.roof ≤ old →
      (n : Nat) → Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)
  specialize : ∀ {F : Frame} {s old : Nat} {a t : E} {r : Role},
    Code (⟨r,neg (E.plug (.p s old) 0 a)⟩::F) → bound (bracket F) ≤ old → a.roof ≤ old →
      t.kind k [] = some (.obj s) → Code (⟨r,neg (E.plug t 0 a)⟩::F)

variable {Code : Frame → Type u}

inductive PCore (Code : Frame → Type u) (k : Nat) (C : Frame) : E → Type u where
  | pair {a b : E} : Cell Code k C (pos a) → Cell Code k C (pos b) → PCore Code k C (.conj a b)
  | family {s n : Nat} {a : E} {f : Frame} {r : Role} :
      bound (bracket f) ≤ n → a.roof ≤ n →
      Code (⟨r,neg (E.plug (.p s n) 0 a)⟩ :: f) →
      Env Code k C f → PCore Code k C (.all s a)
  | deny {a : E} : Cell Code k C (neg a) → PCore Code k C (.neg a)
  | line {x y : E} : ILine k C x y → PCore Code k C (.eq x y)

inductive NCore (Code : Frame → Type u) (k : Nat) (C : Frame) : E → Type u where
  | split {a b : E} {f : Frame} {l r : Role} :
      Code (⟨l,pos a⟩ :: ⟨r,pos b⟩ :: f) →
      Env Code k C f → NCore Code k C (.conj a b)
  | request {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Cell Code k C (neg (E.plug t 0 a)) → NCore Code k C (.all s a)
  | affirm {a : E} : Cell Code k C (pos a) → NCore Code k C (.neg a)
  | takeLine {x y : E} : Kont Code k C x y → NCore Code k C (.eq x y)
  | stop : NCore Code k C .bot

def PCore.value {k : Nat} {C : Frame} {a : E} : PCore Code k C a → Cell Code k C (pos a)
  | .pair u v => .pair u v
  | .family h j p g => .family h j p g
  | .deny q => .deny q
  | .line d => .line d

def NCore.value {k : Nat} {C : Frame} {a : E} : NCore Code k C a → Cell Code k C (neg a)
  | .split K g => .split K g
  | .request t h q => .request t h q
  | .affirm q => .affirm q
  | .takeLine q => .takeLine q
  | .stop => .stop

theorem PCore.rigid {k : Nat} {C : Frame} {a : E} (p : PCore Code k C a) : rootBeta a = none := by
  cases p <;> rfl

theorem NCore.rigid {k : Nat} {C : Frame} {a : E} (p : NCore Code k C a) : rootBeta a = none := by
  cases p <;> rfl

inductive PHead (Code : Frame → Type u) (k : Nat) (C : Frame) : E → Type u where
  | neutral {A : E} {r : Role} : Read C r (pos A) → PHead Code k C A
  | clos {A : E} {f : Frame} {r : Role} :
      Code (⟨r,neg A⟩ :: f) → Env Code k C f → PHead Code k C A
  | posOut {a : E} : Cell Code k C (neg (.neg a)) → PHead Code k C a
  | specOut {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Cell Code k C (pos (.all s a)) → PHead Code k C (E.plug t 0 a)
  | core {a : E} : PCore Code k C a → PHead Code k C a

inductive NHead (Code : Frame → Type u) (k : Nat) (C : Frame) : E → Type u where
  | neutral {A : E} {r : Role} : Read C r (neg A) → NHead Code k C A
  | negOut {a : E} : Cell Code k C (pos (.neg a)) → NHead Code k C a
  | core {a : E} : NCore Code k C a → NHead Code k C a

def PHead.value {k : Nat} {C : Frame} {a : E} : PHead Code k C a → Cell Code k C (pos a)
  | .neutral h => .neutral h
  | .clos L g => .clos L g
  | .posOut q => .posOut q
  | .specOut t h q => .specOut t h q
  | .core q => q.value

def NHead.value {k : Nat} {C : Frame} {a : E} : NHead Code k C a → Cell Code k C (neg a)
  | .neutral h => .neutral h
  | .negOut q => .negOut q
  | .core q => q.value

structure View (H : E → Type u) (A : E) where
  base : E
  n : Nat
  path : Zig rootBeta base A n
  head : H base

def ViewOf (Code : Frame → Type u) (k : Nat) (C : Frame) : Signed → Type u
  | .pos a => View (PHead Code k C) a
  | .neg a => View (NHead Code k C) a

def signedView {k : Nat} {C : Frame} {m : Signed} (p : Cell Code k C m) : ViewOf Code k C m :=
  match p with
  | @Cell.neutral _ _ _ (.pos _) _ e => ⟨_,0,.nil _,.neutral e⟩
  | @Cell.neutral _ _ _ (.neg _) _ e => ⟨_,0,.nil _,.neutral e⟩
  | .clos L g => ⟨_,0,.nil _,.clos L g⟩
  | .posOut q => ⟨_,0,.nil _,.posOut q⟩
  | .specOut t h q => ⟨_,0,.nil _,.specOut t h q⟩
  | .negOut q => ⟨_,0,.nil _,.negOut q⟩
  | .pair u v => ⟨_,0,.nil _,.core (.pair u v)⟩
  | .family h j F g => ⟨_,0,.nil _,.core (.family h j F g)⟩
  | .deny q => ⟨_,0,.nil _,.core (.deny q)⟩
  | .line d => ⟨_,0,.nil _,.core (.line d)⟩
  | .split L g => ⟨_,0,.nil _,.core (.split L g)⟩
  | .request t h q => ⟨_,0,.nil _,.core (.request t h q)⟩
  | .affirm q => ⟨_,0,.nil _,.core (.affirm q)⟩
  | .takeLine d => ⟨_,0,.nil _,.core (.takeLine d)⟩
  | .stop => ⟨_,0,.nil _,.core .stop⟩
  | .castP z v =>
      let d := signedView v
      ⟨d.base,_,appendZig d.path z,d.head⟩
  | .castN z v =>
      let d := signedView v
      ⟨d.base,_,appendZig d.path z,d.head⟩
termination_by structural p

inductive Action (Code : Frame → Type u) (k : Nat) (C : Frame) : Type u where
  | go : Cmd Code k C → Action Code k C
  | andT {r : Role} (a b : E) (x y : Role) : Read C r (pos (.conj a b)) →
      Cmd Code k (⟨x,pos a⟩ :: ⟨y,pos b⟩ :: C) → Action Code k C
  | andF {r : Role} (a b : E) (x y : Role) : Read C r (neg (.conj a b)) →
      Cmd Code k (⟨x,neg a⟩ :: C) → Cmd Code k (⟨y,neg b⟩ :: C) → Action Code k C
  | fresh {r : Role} (s : Nat) (a : E) (n : Nat) (x : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      Cmd Code k (⟨x,neg (E.plug (.p s n) 0 a)⟩ :: C) → Action Code k C
  | betaT {r : Role} (s : Nat) (a t : E) (x : Role) :
      Read C r (pos (.ap (.abs s a) t)) →
      Cmd Code k (⟨x,pos (E.plug t 0 a)⟩ :: C) → Action Code k C
  | betaF {r : Role} (s : Nat) (a t : E) (x : Role) :
      Read C r (neg (.ap (.abs s a) t)) →
      Cmd Code k (⟨x,neg (E.plug t 0 a)⟩ :: C) → Action Code k C
  | notT {r : Role} (a : E) (x : Role) : Read C r (pos (.neg a)) →
      Cmd Code k (⟨x,neg a⟩ :: C) → Action Code k C
  | notF {r : Role} (a : E) (x : Role) : Read C r (neg (.neg a)) →
      Cmd Code k (⟨x,pos a⟩ :: C) → Action Code k C
  | allT {r : Role} (s : Nat) (a t : E) (x : Role) : Read C r (pos (.all s a)) →
      t.kind k [] = some (.obj s) →
      Cmd Code k (⟨x,pos (E.plug t 0 a)⟩ :: C) → Action Code k C
  | done (t : Tree) : t.check k (bracket C) = true → Action Code k C
  | identity {r l : Role} {a : E} : Read C r (pos a) → Read C l (neg a) → Action Code k C

def newRole (C : Frame) (r : Role) (side : Nat) : Role :=
  ⟨r.source, List.replicate ((C.foldl (fun n row => max n row.role.localPath.length) 0)+1) side⟩
def exposeBetaT {k : Nat} {C : Frame} {r : Role} {a x b : E} {n : Nat}
    (hp : Read C r (pos a)) (edge : rootBeta a = some x)
    (q : Cell Code k C (neg b)) (rest : Zig rootBeta x b n) : Action Code k C := by
  obtain ⟨s,body,t,h0,h1⟩ := betaHead edge
  cases h0
  cases h1
  let l := newRole C r 0
  exact .betaT s body t l hp
    (.play (.neutral ⟨0,rfl⟩) (q.lift ⟨l,pos (E.plug t 0 body)⟩) rest)

def exposeBetaF {k : Nat} {C : Frame} {r : Role} {a b y : E} {n : Nat}
    (hn : Read C r (neg b)) (edge : rootBeta b = some y)
    (p : Cell Code k C (pos a)) (rest : Zig rootBeta a y n) : Action Code k C := by
  obtain ⟨s,body,t,h0,h1⟩ := betaHead edge
  cases h0
  cases h1
  let l := newRole C r 0
  exact .betaF s body t l hn
    (.play (p.lift ⟨l,neg (E.plug t 0 body)⟩) (.neutral ⟨0,rfl⟩) rest)
def arithStep {k : Nat} {C F : Frame} {x y : E}
    (d : ILine k F x y) (g : Env Code k C F) (j : Kont Code k C x y) : Action Code k C :=
  match d with
  | .hyp x y h => .go (.play (g.read h) (.takeLine j) (.nil (E.eq x y)))
  | .refl x h => .go (.retLine (.refl x h) j)
  | .sym v => .go (.arith v g (.sym j))
  | .trans p q => .go (.arith p g (.transL q g j))
  | .succ v => .go (.arith v g (.succ j))
  | .add p q => .go (.arith p g (.addL q g j))
  | .mul p q => .go (.arith p g (.mulL q g j))
  | .inj _ _ p => .go (.arith p g (.inj j))
  | .addZ x h => .go (.retLine (.addZ x h) j)
  | .addS x y h v => .go (.retLine (.addS x y h v) j)
  | .mulZ x h => .go (.retLine (.mulZ x h) j)
  | .mulS x y h v => .go (.retLine (.mulS x y h v) j)

def retLineStep {k : Nat} {C : Frame} {x y : E}
    (d : ILine k C x y) (j : Kont Code k C x y) : Action Code k C :=
  match j with
  | .use q => .go (.play (.line d) q (.nil (E.eq x y)))
  | .refute t => .done (.impossible t d.erase) (by simp [Tree.check,d.erase_check])
  | .sym z => .go (.retLine (.sym d) z)
  | .succ z => .go (.retLine (.succ d) z)
  | .inj z => .go (.retLine (.inj _ _ d) z)
  | .transL p g z => .go (.arith p g (.transR d z))
  | .transR p z => .go (.retLine (.trans p d) z)
  | .addL p g z => .go (.arith p g (.addR d z))
  | .addR p z => .go (.retLine (.add p d) z)
  | .mulL p g z => .go (.arith p g (.mulR d z))
  | .mulR p z => .go (.retLine (.mul p d) z)

def emitPosCore {k : Nat} {C : Frame} {r : Role} {A : E}
    (ops : ScopeOps Code k) (p : PCore Code k C A) (h : Read C r (neg A)) : Action Code k C := by
  cases p with
  | @pair a b u v =>
      let l := newRole C r 0
      let m := newRole C r 1
      exact .andF a b l m h
        (.play (u.lift ⟨l,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (v.lift ⟨m,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b))
  | @family s old a F r' hf ha T g =>
      let m := bound (bracket C)
      let l := newRole C r 0
      let row : Row := ⟨l,neg (E.plug (.p s m) 0 a)⟩
      exact .fresh s a m l h (Nat.le_refl _)
        (.exec (ops.rebase T hf ha m) (.cons (.neutral ⟨0,rfl⟩) (g.lift row)))
  | @deny a q =>
      let x := newRole C r 0
      let row : Row := ⟨x,pos a⟩
      exact .notF a x h (.play (.neutral ⟨0,rfl⟩) (q.lift row) (.nil a))
  | line d =>
      exact .done (.clashE d.erase) (by simp only [Tree.check,d.erase_check,d.erase_ends,h.mem,decide_true,Bool.true_and])

def emitNegCore {k : Nat} {C : Frame} {r : Role} {A : E}
    (h : Read C r (pos A)) (q : NCore Code k C A) : Action Code k C := by
  cases q with
  | @split a b F l m T g =>
      let x := newRole C r 0
      let y := newRole C r 1
      let p : Row := ⟨x,pos a⟩
      let q : Row := ⟨y,pos b⟩
      exact .andT a b x y h
        (.exec T (.cons (.neutral ⟨0,rfl⟩) (.cons (.neutral ⟨1,rfl⟩) ((g.lift q).lift p))))
  | @request s a t ht w =>
      let x := newRole C r 0
      let row : Row := ⟨x,pos (E.plug t 0 a)⟩
      exact .allT s a t x h ht (.play (.neutral ⟨0,rfl⟩) (w.lift row) (.nil (E.plug t 0 a)))
  | @affirm a w =>
      let x := newRole C r 0
      let row : Row := ⟨x,neg a⟩
      exact .notT a x h (.play (w.lift row) (.neutral ⟨0,rfl⟩) (.nil a))
  | @takeLine a b j => exact .go (.retLine (.hyp a b h) j)
  | stop => exact .done .bot (decide_eq_true h.mem)

def coreToNeutral {k : Nat} {C : Frame} {r : Role} {A B : E} {n : Nat}
    (ops : ScopeOps Code k) (p : PCore Code k C A) (h : Read C r (neg B)) (z : Zig rootBeta A B n) : Action Code k C := by
  obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil _ => exact emitPosCore ops p h
  | cons e q => exact exposeBetaF h e p.value (reverseZig (pathZig q))

def neutralToCore {k : Nat} {C : Frame} {r : Role} {A B : E} {n : Nat}
    (h : Read C r (pos A)) (q : NCore Code k C B) (z : Zig rootBeta A B n) : Action Code k C := by
  obtain ⟨⟨_,walk⟩,_⟩ := z.toRigid q.rigid
  cases walk with
  | nil _ => exact emitNegCore h q
  | cons e s => exact exposeBetaT h e q.value (pathZig s)

def coreToCore {k : Nat} {C : Frame} {A : E}
    (ops : ScopeOps Code k) (p : PCore Code k C A) (q : NCore Code k C A) : Action Code k C := by
  cases p with
  | pair u v =>
      cases q with
      | split K g => exact .go (.exec K (.cons u (.cons v g)))
  | family hf ha T g =>
      cases q with
      | request t ht q => exact .go (.exec (ops.specialize T hf ha ht) (.cons q g))
  | deny n =>
      cases q with
      | affirm p => exact .go (.play p n (.nil _))
  | line d =>
      cases q with
      | takeLine j => exact .go (.retLine d j)

def neutralPaths {k : Nat} {C : Frame} {r l : Role} {a b meet : E} {n m : Nat}
    (hp : Read C r (pos a)) (hn : Read C l (neg b))
    (p : Path rootBeta a meet n) (q : Path rootBeta b meet m) : Action Code k C := by
  cases p with
  | nil _ =>
      cases q with
      | nil _ => exact .identity hp hn
      | cons e s => exact exposeBetaF hn e (.neutral hp) (reverseZig (pathZig s))
  | cons e s => exact exposeBetaT hp e (.neutral hn) (appendZig (pathZig s) (reverseZig (pathZig q)))

def runNegativeOut {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (p : Cell Code k C (pos A)) (w : Cell Code k C (pos (.neg B)))
    (z : Zig rootBeta A B n) : Action Code k C :=
  .go (.play w (.affirm (.castP z p)) (.nil (E.neg B)))

def heads {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (ops : ScopeOps Code k) (p : PHead Code k C A) (q : NHead Code k C B) (z : Zig rootBeta A B n) : Action Code k C := by
  cases p with
  | neutral hp =>
      cases q with
      | neutral hn =>
          let w := z.valley
          exact neutralPaths hp hn w.left w.right
      | negOut w => exact runNegativeOut (.neutral hp) w z
      | core w => exact neutralToCore hp w z
  | clos L g =>
      exact .go (.exec L (.cons (.castN (reverseZig z) q.value) g))
  | posOut w =>
      exact .go (.play (.deny (.castN (reverseZig z) q.value)) w (.nil _))
  | @specOut s a t ht w =>
      exact .go (.play w (.request t ht (.castN (reverseZig z) q.value)) (.nil (E.all s a)))
  | core w =>
      cases q with
      | neutral hn => exact coreToNeutral ops w hn z
      | negOut q => exact runNegativeOut w.value q z
      | core q =>
          have h := rigidEq z w.rigid q.rigid
          exact coreToCore ops w (h.symm ▸ q)

def playStep {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (ops : ScopeOps Code k) (p : Cell Code k C (pos A)) (q : Cell Code k C (neg B)) (z : Zig rootBeta A B n) : Action Code k C :=
  let l := signedView p
  let r := signedView q
  heads ops l.head r.head (appendZig (appendZig l.path z) (reverseZig r.path))

#print axioms heads
#print axioms playStep
end StockLazyUnifiedPlay
