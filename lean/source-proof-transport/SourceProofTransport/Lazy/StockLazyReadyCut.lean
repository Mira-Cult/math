import SourceProofTransport.Lazy.StockLazyRouteEnv

set_option warningAsError true

namespace StockLazyReadyCut
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockReadyAll (Value SourceTree)

/-- The one new positive capture is the exact unopened source closure.
All old cells retain their true v2 value, including posOut/negOut/specOut.
Only the proof comparison needs a Realization; construction does not. -/
inductive Slot (R : Root) (k : Nat) (C : Frame) : Signed → Type where
  | ready {m : Signed} : Value k C m → Slot R k C m
  | loan {F : Frame} {a : E} {l : Role} :
      View R k (⟨l,neg a⟩::F) → StockReadyAll.Env k C F → Slot R k C (pos a)

def Slot.eager {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (o : StockLazyRun.Realization R k) : Slot R k C m → Value k C m
  | .ready q => q
  | .loan L g => .suspend (StockLazyRun.View.eager L o) g

inductive Env (R : Root) (k : Nat) (C : Frame) : Frame → Type where
  | nil : Env R k C []
  | cons {F : Frame} {e : Row} : Slot R k C e.sign → Env R k C F → Env R k C (e::F)

def Env.ofReady {R : Root} {k : Nat} {C F : Frame} : StockReadyAll.Env k C F → Env R k C F
  | .nil => .nil
  | .cons a g => .cons (.ready a) (ofReady g)

def Env.eager {R : Root} {k : Nat} {C F : Frame} (o : StockLazyRun.Realization R k) :
    Env R k C F → StockReadyAll.Env k C F
  | .nil => .nil
  | .cons v g => .cons (v.eager o) (g.eager o)

def Env.read {R : Root} {k : Nat} {C F : Frame} {m : Signed} {r : Role}
    (g : Env R k C F) (q : Read F r m) : Slot R k C m := by
  cases g with
  | nil => have e := q.hit; simp at e
  | @cons A x head tail =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have same : x = ⟨r,m⟩ := Option.some.inj hit
      cases same
      exact head
    | succ i => exact tail.read ⟨i,hit⟩
termination_by structural g

def Env.pull {R : Root} {k : Nat} {C F D : Frame} (g : Env R k C F) :
    ThinMap F D → Env R k C D
  | .nil => .nil
  | .cons p q => .cons (g.read p) (g.pull q)

theorem Env.eager_ofReady {R : Root} {k : Nat} {C F : Frame} (e : StockReadyAll.Env k C F)
    (o : StockLazyRun.Realization R k) :
    (Env.ofReady e).eager o = e := by
  cases e with
  | nil => rfl
  | cons head tail =>
    change StockReadyAll.Env.cons head ((Env.ofReady tail).eager o) = _
    rw [eager_ofReady tail o]
termination_by structural e

theorem Env.read_ofReady {R : Root} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : StockReadyAll.Env k C F) (p : Read F r m) :
    (Env.ofReady (R:=R) g).read p = .ready (g.read p) := by
  cases g with
  | nil => have e := p.hit; simp at e
  | @cons D x v tail =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero =>
      have same : x = ⟨r,m⟩ := Option.some.inj hit
      cases same
      rfl
    | succ i => exact read_ofReady tail ⟨i,hit⟩
termination_by structural g


theorem Env.read_eager {R : Root} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env R k C F) (p : Read F r m) (o : StockLazyRun.Realization R k) :
    (g.read p).eager o = (g.eager o).read p := by
  cases g with
  | nil => have e := p.hit; simp at e
  | @cons D x v tail =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero =>
      have same : x = ⟨r,m⟩ := Option.some.inj hit
      cases same
      rfl
    | succ i => exact read_eager tail ⟨i,hit⟩ o
termination_by structural g

theorem Env.pull_eager {R : Root} {k : Nat} {C F D : Frame}
    (g : Env R k C F) (p : ThinMap F D) (o : StockLazyRun.Realization R k) :
    (g.pull p).eager o = (g.eager o).pull p := by
  induction p with
  | nil => rfl
  | @cons r m D h p ih =>
    change StockReadyAll.Env.cons (r := ⟨r,m⟩) ((g.read h).eager o) ((g.pull p).eager o) =
      StockReadyAll.Env.cons (r := ⟨r,m⟩) ((g.eager o).read h) ((g.eager o).pull p)
    rw [Env.read_eager,ih]

structure RightPending (R : Root) (k : Nat) (C F : Frame) where
  a : E
  l : Role
  r : Role
  left : View R k (⟨l,neg a⟩::F)
  right : View R k (⟨r,pos a⟩::F)
  good : a.kind k [] = some .fm
  capture : StockReadyAll.Env k C F

def fromShell {R : Root} {k : Nat} {C F : Frame} (s : Shell R k F)
    (g : StockReadyAll.Env k C F) : Option (RightPending R k C F) :=
  match s with
  | .cut a l r ok L P => some ⟨a,l,r,L,P,ok,g⟩
  | .andF .. => none

def fromSource {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F) (hk : 1 < k)
    (g : StockReadyAll.Env k C F) : Option (RightPending R k C F) := do
  let h ← StockLazyRun.getCache u
  fromShell (reveal h hk) g

def RightPending.rightEnv {R : Root} {k : Nat} {C F : Frame} (p : RightPending R k C F) :
    Env R k C (⟨p.r,pos p.a⟩::F) :=
  .cons (.loan p.left p.capture) (.ofReady p.capture)

def RightPending.enterRight {R : Root} {k : Nat} {C F : Frame} (p : RightPending R k C F) :
    Env R k C p.right.canonical :=
  p.rightEnv.pull p.right.pull

theorem RightPending.incoming {R : Root} {k : Nat} {C F : Frame} (p : RightPending R k C F) :
    p.rightEnv.read (r:=p.r) (m:=pos p.a) ⟨0,rfl⟩ = .loan p.left p.capture := rfl

theorem RightPending.inherited {R : Root} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (p : RightPending R k C F) (q : Read F r m) :
    p.rightEnv.read (StockReadyMath.liftRead q ⟨p.r,pos p.a⟩) = .ready (p.capture.read q) := by
  rcases q with ⟨i,h⟩
  exact Env.read_ofReady p.capture ⟨i,h⟩

theorem RightPending.firstActual {R : Root} {k : Nat} {C F : Frame}
    (p : RightPending R k C F) (o : StockLazyRun.Realization R k) :
    StockReadyAll.step
      (.exec (.cut p.a p.l p.r p.good (StockLazyRun.View.eager p.left o) (StockLazyRun.View.eager p.right o)) p.capture) =
    .go (.exec (StockLazyRun.View.eager p.right o) (p.rightEnv.eager o)) := by
  change StockReadyAll.Action.go (.exec (StockLazyRun.View.eager p.right o) (.cons (.suspend (StockLazyRun.View.eager p.left o) p.capture) p.capture)) =
    .go (.exec (StockLazyRun.View.eager p.right o) (.cons (.suspend (StockLazyRun.View.eager p.left o) p.capture) ((Env.ofReady p.capture).eager o)))
  rw [Env.eager_ofReady]

theorem RightPending.secondActual {R : Root} {k : Nat} {C F : Frame}
    (p : RightPending R k C F) (o : StockLazyRun.Realization R k) :
    StockReadyAll.step
      (.exec (StockLazyRun.View.eager p.right o) (p.rightEnv.eager o)) =
    .go (.exec (o p.right.h) (p.enterRight.eager o)) := by
  change StockReadyAll.Action.go (.exec (o p.right.h) ((p.rightEnv.eager o).pull p.right.pull)) =
    .go (.exec (o p.right.h) ((p.rightEnv.pull p.right.pull).eager o))
  rw [Env.pull_eager]


/-- The selected negative payload is exactly the v2 delivered neutral/
head after signedView. In particular an already-casted value must not
receive an extra structural nil cast just because the payload agrees. -/
def delivered {k : Nat} {C : Frame} {a : E}
    (b : Value k C (neg a)) : Value k C (neg a) :=
  let d := StockReadyAll.signedView b
  .castN (StockReadyAll.reverseZig (StockReadyAll.reverseZig d.path)) d.head.value

theorem returnedDelivered {k : Nat} {C : Frame} {a : E} {r : Role}
    (h : Read C r (neg a)) :
    delivered (.castN (.nil a) (.neutral h) : Value k C (neg a)) =
      .castN (.nil a) (.neutral h) := rfl

/-- Only the actual selected loan opens. No supplier is evaluated by
entry to the right. This is a typed local call, not a duplicate grant. -/
def force {R : Root} {k : Nat} {C : Frame} {a : E} (v : Slot R k C (pos a))
    (b : Value k C (neg a)) : Option (StockLazyRouteEnv.AtSource R k C) :=
  match v with
  | .ready _ => none
  | .loan L g => some ⟨L.canonical,L.h,(StockReadyAll.Env.cons (delivered b) g).pull L.pull⟩

theorem loan_force_boundary {R : Root} {k : Nat} {C F : Frame} {a : E} {l t : Role}
    (L : View R k (⟨l,neg a⟩::F)) (g : StockReadyAll.Env k C F) (q : Read C t (neg a))
    (o : StockLazyRun.Realization R k) :
    StockReadyAll.step (.play ((Slot.loan L g).eager o) (.neutral q) (.nil a)) =
      .go (.exec (StockLazyRun.View.eager L o) (.cons (.castN (.nil a) (.neutral q)) g)) := rfl


theorem loan_force_general {R : Root} {k : Nat} {C F : Frame} {a : E} {l : Role}
    (L : View R k (⟨l,neg a⟩::F)) (g : StockReadyAll.Env k C F)
    (q : Value k C (neg a)) (o : StockLazyRun.Realization R k) :
    StockReadyAll.step (.play ((Slot.loan L g).eager o) q (.nil a)) =
      .go (.exec (StockLazyRun.View.eager L o) (.cons (delivered q) g)) := rfl

#print axioms fromSource
#print axioms RightPending.firstActual
#print axioms loan_force_boundary
end StockLazyReadyCut
