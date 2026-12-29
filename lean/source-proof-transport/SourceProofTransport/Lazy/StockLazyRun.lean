import SourceProofTransport.Lazy.StockLazyShellLocal

set_option warningAsError true

namespace StockLazyRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal

/-- Fragment: exact neutral negative port, optionally returned through the
degree-zero cast installed by an ordinary v2 suspension. -/
inductive Negative (C : Frame) (a : E) : Type where
  | plain {r : Role} : Read C r (neg a) → Negative C a
  | returned {r : Role} : Read C r (neg a) → Negative C a

def Negative.owner {C : Frame} {a : E} : Negative C a → (r : Role) × Read C r (neg a)
  | @Negative.plain _ _ r h | @Negative.returned _ _ r h => ⟨r,h⟩

def Negative.selected {C : Frame} {a : E} (q : Negative C a) : Negative C a :=
  .returned q.owner.2

def Negative.lift {C : Frame} {a : E} (q : Negative C a) (x : Row) : Negative (x::C) a :=
  match q with
  | .plain h => .plain (StockReadyMath.liftRead h x)
  | .returned h => .returned (StockReadyMath.liftRead h x)

def Negative.eager {k : Nat} {C : Frame} {a : E} :
    Negative C a → StockReadyAll.Value k C (neg a)
  | .plain h => .neutral h
  | .returned h => .castN (.nil a) (.neutral h)

theorem Negative.selected_eager {k : Nat} {C : Frame} {a : E} (q : Negative C a) :
    q.selected.eager (k:=k) = StockReadyAll.selectedAt q.eager := by cases q <;> rfl

mutual
inductive Value (R : Root) (k : Nat) (C : Frame) : Signed → Type where
  | neutralP {a : E} {r : Role} : Read C r (pos a) → Value R k C (pos a)
  | negative {a : E} : Negative C a → Value R k C (neg a)
  | delay {a : E} {F : Frame} {p : Role} :
      View R k (⟨p,neg a⟩::F) → Env R k C F → Value R k C (pos a)
  | pair {a b : E} : Value R k C (pos a) → Value R k C (pos b) →
      Value R k C (pos (.conj a b))
inductive Env (R : Root) (k : Nat) (C : Frame) : Frame → Type where
  | nil : Env R k C []
  | cons {x : Row} {F : Frame} : Value R k C x.sign → Env R k C F → Env R k C (x::F)
end

mutual
def Value.lift {R : Root} {k : Nat} {C : Frame} {s : Signed}
    (v : Value R k C s) (x : Row) : Value R k (x::C) s :=
  match v with
  | .neutralP h => .neutralP (StockReadyMath.liftRead h x)
  | .negative h => .negative (h.lift x)
  | .delay d g => .delay d (g.lift x)
  | .pair l r => .pair (l.lift x) (r.lift x)
termination_by structural v
def Env.lift {R : Root} {k : Nat} {C F : Frame}
    (g : Env R k C F) (x : Row) : Env R k (x::C) F :=
  match g with
  | .nil => .nil
  | .cons a t => .cons (a.lift x) (t.lift x)
termination_by structural g
end

def neutral {R : Root} {k : Nat} {C : Frame} {r : Role} {s : Signed}
    (h : Read C r s) : Value R k C s :=
  match s with
  | .pos _ => .neutralP h
  | .neg _ => .negative (.plain h)

def Env.seed {R : Root} {k : Nat} (F : Frame) : Env R k F F :=
  match F with
  | [] => .nil
  | x::xs => .cons (neutral ⟨0,rfl⟩) ((Env.seed xs).lift x)

def Env.read {R : Root} {k : Nat} {C F : Frame} {r : Role} {s : Signed}
    (g : Env R k C F) (h : Read F r s) : Value R k C s := by
  cases g with
  | nil =>
    have hit := h.hit
    simp at hit
  | @cons x F a g =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have eq := Option.some.inj hit
      cases eq
      exact a
    | succ n => exact g.read ⟨n,hit⟩
termination_by structural g

def Env.pull {R : Root} {k : Nat} {C F D : Frame} (g : Env R k C F)
    (p : ThinMap F D) : Env R k C D :=
  match p with
  | .nil => .nil
  | .cons h u => .cons (g.read h) (g.pull u)
termination_by structural p

def negativeAt {R : Root} {k : Nat} {C : Frame} {a : E} :
    Value R k C (neg a) → Negative C a
  | .negative h => h

structure Demand (R : Root) (k : Nat) (C : Frame) where
  frame : Frame
  h : Handle R k frame
  leaf : Leaf h
  env : Env R k C frame

inductive Cmd (R : Root) (k : Nat) (C : Frame) : Type where
  | source {F : Frame} : Handle R k F → Env R k C F → Cmd R k C
  | shell {F : Frame} : Shell R k F → Env R k C F → Cmd R k C
  | pull {F : Frame} : View R k F → Env R k C F → Cmd R k C
  | play {a : E} : Value R k C (pos a) → Negative C a → Cmd R k C

inductive Action (R : Root) (k : Nat) (C : Frame) : Type where
  | reveal : Cmd R k C → Action R k C
  | go : Cmd R k C → Action R k C
  | andF {f : Role} (a b : E) (l r : Role) : Read C f (neg (.conj a b)) →
      Cmd R k (⟨l,neg a⟩::C) → Cmd R k (⟨r,neg b⟩::C) → Action R k C
  | identity {a : E} {r l : Role} : Read C r (pos a) → Read C l (neg a) → Action R k C
  | request : Demand R k C → Action R k C
  | outside : Site → Action R k C

def getCache {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Option (HeadCache h) :=
  match tag : h.source.cursor.proof with
  | .cut a L R => some (.cut a L R tag (cutInput (tag ▸ h.source.checked)))
  | .andR L R => some (.andR L R tag (andInput (tag ▸ h.source.checked)))
  | _ => none

def execShell {R : Root} {k : Nat} {C F : Frame} (s : Shell R k F) (g : Env R k C F) :
    Action R k C :=
  match s with
  | .cut _ _ _ _ L K => .go (.pull K (.cons (.delay L g) g))
  | .andF _ _ _ _ h L K => .go (.play (.pair (.delay L g) (.delay K g)) (negativeAt (g.read h)))

def play {R : Root} {k : Nat} {C : Frame} {a : E} (p : Value R k C (pos a))
    (q : Negative C a) : Action R k C :=
  match p with
  | .neutralP h => .identity h q.owner.2
  | .delay v g => .go (.pull v (.cons (.negative q.selected) g))
  | .pair l r =>
      let i := StockReadyAll.newRole C q.owner.1 0
      let j := StockReadyAll.newRole C q.owner.1 1
      .andF _ _ i j q.owner.2
        (.play (l.lift ⟨i,neg _⟩) (.plain ⟨0,rfl⟩))
        (.play (r.lift ⟨j,neg _⟩) (.plain ⟨0,rfl⟩))

def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) : Cmd R k C → Action R k C
  | .source h g =>
      match getCache h with
      | some c => .reveal (.shell (StockLazyShellLocal.reveal c hk) g)
      | none =>
        match Leaf.prepare h with
        | some leaf => .request ⟨_,h,leaf,g⟩
        | none => .outside h.source.path
  | .shell s g => execShell s g
  | .pull v g => .go (.source v.h (g.pull v.pull))
  | .play p q => play p q

def start {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Cmd R k F :=
  .source h (Env.seed F)

inductive BadResult (R : Root) (k : Nat) where
  | pending (C : Frame) : Cmd R k C → StockArithmeticTerminal.badRoof (bracket C) = true → BadResult R k
  | selected (C : Frame) : Demand R k C → StockArithmeticTerminal.badRoof (bracket C) = true → BadResult R k
  | outside (path : Site) : BadResult R k

def badChoose {R : Root} {k : Nat} {C : Frame} (a : Action R k C)
    (h : StockArithmeticTerminal.badRoof (bracket C) = true) : BadResult R k := by
  cases a with
  | reveal j | go j => exact .pending C j h
  | andF A B l r focus L K =>
    if hy : StockArithmeticTerminal.bad B = true then
      exact .pending _ K (StockArithmeticTerminal.badCons h hy)
    else
      have casesAB : (StockArithmeticTerminal.bad A || StockArithmeticTerminal.bad B) = true :=
        StockArithmeticTerminal.badNegative h focus.mem
      have hx : StockArithmeticTerminal.bad A = true :=
        (Bool.or_eq_true_iff.mp casesAB).resolve_right hy
      exact .pending _ L (StockArithmeticTerminal.badCons h hx)
  | identity p _ => exact False.elim (StockArithmeticTerminal.badPositive h _ p.mem)
  | request d => exact .selected C d h
  | outside path => exact .outside path

end StockLazyRun
namespace StockLazyRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal

/-- Mathematical eager comparison only. No value of this type is read by
next, getCache, play, execShell, or badChoose. -/
abbrev Realization (R : Root) (k : Nat) :=
  ∀ {F : Frame}, Handle R k F → StockIndexedCutTree.Full.ITree k F

def View.eager {R : Root} {k : Nat} {F : Frame} (v : View R k F) (o : Realization R k) :
    StockIndexedCutTree.Full.ITree k F := v.plug (o v.h)

mutual
def Value.eager {R : Root} {k : Nat} {C : Frame} {s : Signed} (o : Realization R k)
    (v : Value R k C s) : StockReadyAll.Value k C s :=
  match v with
  | .neutralP r => .neutral r
  | .negative r => r.eager
  | .delay L g => .suspend (View.eager L o) (g.eager o)
  | .pair l r => .pair (l.eager o) (r.eager o)
termination_by structural v
def Env.eager {R : Root} {k : Nat} {C F : Frame} (o : Realization R k)
    (g : Env R k C F) : StockReadyAll.Env k C F :=
  match g with
  | .nil => .nil
  | .cons a g => .cons (a.eager o) (g.eager o)
termination_by structural g
end

theorem Negative.eager_lift {k : Nat} {C : Frame} {a : E} (q : Negative C a) (x : Row) :
    (q.lift x).eager (k:=k) = (q.eager (k:=k)).lift x := by
  cases q <;> rfl

mutual
theorem Value.eager_lift {R : Root} {k : Nat} {C : Frame} {s : Signed}
    (o : Realization R k) (v : Value R k C s) (x : Row) :
    (v.lift x).eager o = (v.eager o).lift x := by
  cases v with
  | neutralP => rfl
  | negative h => exact h.eager_lift x
  | delay t g =>
    change StockReadyAll.Value.suspend (View.eager t o) ((g.lift x).eager o) =
      StockReadyAll.Value.suspend (View.eager t o) ((g.eager o).lift x)
    rw [Env.eager_lift o g x]
  | pair p q =>
    change StockReadyAll.Value.pair ((p.lift x).eager o) ((q.lift x).eager o) =
      StockReadyAll.Value.pair ((p.eager o).lift x) ((q.eager o).lift x)
    rw [Value.eager_lift o p x,Value.eager_lift o q x]
termination_by structural v
theorem Env.eager_lift {R : Root} {k : Nat} {C F : Frame}
    (o : Realization R k) (g : Env R k C F) (x : Row) :
    (g.lift x).eager o = (g.eager o).lift x := by
  cases g with
  | nil => rfl
  | cons v t =>
    change StockReadyAll.Env.cons ((v.lift x).eager o) ((t.lift x).eager o) =
      StockReadyAll.Env.cons ((v.eager o).lift x) ((t.eager o).lift x)
    rw [Value.eager_lift o v x, Env.eager_lift o t x]
termination_by structural g
end

theorem Env.eager_read {R : Root} {k : Nat} {C F : Frame} {r : Role} {s : Signed}
    (o : Realization R k) (g : Env R k C F) (h : Read F r s) :
    (g.read h).eager o = (g.eager o).read h := by
  cases g with
  | nil =>
    have bad := h.hit
    simp at bad
  | @cons x F v t =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have e := Option.some.inj hit
      cases e
      rfl
    | succ n => exact eager_read o t ⟨n,hit⟩
termination_by structural g

theorem Env.eager_pull {R : Root} {k : Nat} {C F D : Frame}
    (o : Realization R k) (g : Env R k C F) (q : ThinMap F D) :
    (g.pull q).eager o = (g.eager o).pull q := by
  cases q with
  | nil => rfl
  | @cons r s D a t =>
    change StockReadyAll.Env.cons (r:=⟨r,s⟩) ((g.read a).eager o) ((g.pull t).eager o) =
      StockReadyAll.Env.cons (r:=⟨r,s⟩) ((g.eager o).read a) ((g.eager o).pull t)
    rw [Env.eager_read,Env.eager_pull]
termination_by structural q

def Shell.eager {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) (o : Realization R k) :
    StockIndexedCutTree.Full.ITree k F :=
  match s with
  | .cut a l r wf L K => .cut a l r wf (View.eager L o) (View.eager K o)
  | .andF a b l r h L K => .andF a b l r h (View.eager L o) (View.eager K o)

def Cmd.eager {R : Root} {k : Nat} {C : Frame} (o : Realization R k) :
    Cmd R k C → StockReadyAll.Cmd k C
  | .source h g => .exec (o h) (g.eager o)
  | .shell s g => .exec (Shell.eager s o) (g.eager o)
  | .pull v g => .exec (View.eager v o) (g.eager o)
  | .play (a:=a) p q => .play (p.eager o) q.eager (.nil a)

def Action.eager {R : Root} {k : Nat} {C : Frame} (o : Realization R k) :
    Action R k C → Option (StockReadyAll.Action k C)
  | .go j => some (.go (j.eager o))
  | .identity p n => some (.identity p n)
  | .andF a b l r h u v => some (.andF a b l r h (u.eager o) (v.eager o))
  | .reveal _ | .request _ | .outside _ => none

theorem negativeAt_eager {R : Root} {k : Nat} {C : Frame} {a : E}
    (o : Realization R k) (v : Value R k C (neg a)) :
    (negativeAt v).eager (k:=k) = v.eager o := by cases v <;> rfl

theorem shell_eager_step {R : Root} {k : Nat} {C F : Frame}
    (o : Realization R k) (s : Shell R k F) (g : Env R k C F) (hk : 1 < k) :
    (next hk (.shell s g)).eager o =
      some (StockReadyAll.step (Cmd.eager o (.shell s g))) := by
  cases s with
  | cut => rfl
  | andF a b l r h L K =>
    change some (StockReadyAll.Action.go (StockReadyAll.Cmd.play
      (.pair (.suspend (View.eager L o) (g.eager o)) (.suspend (View.eager K o) (g.eager o)))
        (negativeAt (g.read h)).eager (.nil (E.conj a b)))) =
      some (StockReadyAll.Action.go (StockReadyAll.Cmd.play
      (.pair (.suspend (View.eager L o) (g.eager o)) (.suspend (View.eager K o) (g.eager o)))
        ((g.eager o).read h) (.nil (E.conj a b))))
    rw [negativeAt_eager,Env.eager_read]

theorem pull_eager_step {R : Root} {k : Nat} {C F : Frame}
    (o : Realization R k) (v : View R k F) (g : Env R k C F) (hk : 1 < k) :
    (next hk (.pull v g)).eager o =
      some (StockReadyAll.step (Cmd.eager o (.pull v g))) := by
  change some (StockReadyAll.Action.go (StockReadyAll.Cmd.exec (o v.h) ((g.pull v.pull).eager o))) =
    some (StockReadyAll.Action.go (StockReadyAll.Cmd.exec (o v.h) ((g.eager o).pull v.pull)))
  rw [Env.eager_pull]

private theorem pair_v2 {k : Nat} {C : Frame} {a b : E} {f : Role}
    (x : StockReadyAll.Value k C (pos a)) (y : StockReadyAll.Value k C (pos b))
    (h : Read C f (neg (.conj a b))) (q : Negative C (.conj a b)) (qr : q.owner = ⟨f,h⟩) :
    StockReadyAll.step (.play (.pair x y) q.eager (.nil (E.conj a b))) =
      .andF a b (StockReadyAll.newRole C f 0) (StockReadyAll.newRole C f 1) h
        (.play (x.lift ⟨StockReadyAll.newRole C f 0,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (y.lift ⟨StockReadyAll.newRole C f 1,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b)) := by
  cases q <;> cases qr <;> rfl

theorem play_eager_step {R : Root} {k : Nat} {C : Frame} {a : E}
    (o : Realization R k) (p : Value R k C (pos a)) (q : Negative C a) (hk : 1 < k) :
    (next hk (.play p q)).eager o =
      some (StockReadyAll.step (Cmd.eager o (.play p q))) := by
  cases p with
  | neutralP h => cases q <;> rfl
  | delay v g => cases q <;> rfl
  | @pair a b x y =>
    let f := q.owner.1
    let h := q.owner.2
    let l := StockReadyAll.newRole C f 0
    let r := StockReadyAll.newRole C f 1
    let A : Row := ⟨l,neg a⟩
    let B : Row := ⟨r,neg b⟩
    change some (StockReadyAll.Action.andF a b l r h
      (.play ((x.lift A).eager o) (.neutral ⟨0,rfl⟩) (.nil a))
      (.play ((y.lift B).eager o) (.neutral ⟨0,rfl⟩) (.nil b))) =
      some (StockReadyAll.step (.play (.pair (x.eager o) (y.eager o)) q.eager (.nil (E.conj a b))))
    rw [pair_v2 (x.eager o) (y.eager o) h q rfl,Value.eager_lift,Value.eager_lift]

theorem reveal_stutters {R : Root} {k : Nat} {C F : Frame}
    (o : Realization R k) (h : Handle R k F) (g : Env R k C F) (c : HeadCache h) (hk : 1 < k)
    (code : o h = Shell.eager (StockLazyShellLocal.reveal c hk) o) :
    Cmd.eager o (.source h g) = Cmd.eager o (.shell (StockLazyShellLocal.reveal c hk) g) :=
  congrArg (fun p => StockReadyAll.Cmd.exec p (g.eager o)) code

def BadResult.eager {R : Root} {k : Nat} (o : Realization R k) :
    BadResult R k → Option (StockReadyAll.BadState k)
  | .pending C j h => some ⟨C,⟨j.eager o,h⟩⟩
  | .selected .. | .outside _ => none

/-- The exact v2 choice and same selected roof, not merely a comparable
bad branch. A premise action emits two dormant commands; only one is read. -/
theorem badEager {R : Root} {k : Nat} {C : Frame} (o : Realization R k)
    (a : Action R k C) (h : StockArithmeticTerminal.badRoof (bracket C) = true)
    {b : StockReadyAll.Action k C} (linked : a.eager o = some b) :
    (badChoose a h).eager o = some (b.badSuccessor h) := by
  cases a with
  | reveal | request | outside => cases linked
  | identity p _ => exact False.elim (StockArithmeticTerminal.badPositive h _ p.mem)
  | go j =>
    cases Option.some.inj linked
    rfl
  | andF A B l r focus L K =>
    cases Option.some.inj linked
    by_cases hy : StockArithmeticTerminal.bad B = true
    · simp [badChoose,StockReadyAll.Action.badSuccessor,hy,BadResult.eager]
    · simp [badChoose,StockReadyAll.Action.badSuccessor,hy,BadResult.eager]

#print axioms shell_eager_step
#print axioms play_eager_step
#print axioms badEager

end StockLazyRun
