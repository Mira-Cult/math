import OperationalController.Physical.DisplayReadback
/-! Exact source display reconstruction: ExactId, Retain, Display. -/

/-!
**Search terms** · ordered identity expansion | terminal slots |
readback of a general clash | exact unmarked idEmit printer

An identity can mention equal-print rows from any part of the frame.
Expand with the actual two reads, without reconstructing either from
membership after erasure. The fresh name comes from the full frame.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened CutTree)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLazyShellLocal (Thin.front Thin.drop Thin.rotate Thin.rehost)
open StockScopeReady (transport rebase)
open StockSponsor.Live.Eager (same pick expandId)
variable {l : Role}

open StockLogicalBase (embed)

abbrev Real (k : Nat) (C : Frame) (t : Tree) :=
  {p : SourceTree k C // p.erase = embed t}

theorem neg_wf (h : OK k [] (.neg a) .fm) : OK k [] a .fm := by
  cases h; assumption

theorem and_wf (h : OK k [] (.conj a b) .fm) :
    OK k [] a .fm ∧ OK k [] b .fm := by
  cases h; constructor <;> assumption

theorem all_wf {s : Nat} (h : OK k [] (.all s a) .fm) :
    s < k ∧ OK k [s] a .fm := by
  cases h; constructor <;> assumption

def exactId (n : Nat) (p : Read C l (pos a)) (q : Read C r (neg a))
    (w : OK k [] a .fm) (room : idDepth a < n) :
    Real k C (idEmit n (bracket C) a) := by
  induction n generalizing C a l r with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ n ih =>
    cases a
    case bot => exact ⟨.bot p,rfl⟩
    case ap x y => exact ⟨.ident x y p q,rfl⟩
    case eq x y => exact ⟨.clashE (.hyp x y p) q,rfl⟩
    case neg a =>
      let x := newRole C l 0
      let y := newRole C r 1
      let b : Row := ⟨x,neg a⟩
      let d : Row := ⟨y,pos a⟩
      let t := ih (C:=d::b::C) (l:=y) (r:=x) ⟨0,rfl⟩ ⟨1,rfl⟩ (neg_wf w)
        (by simpa [idDepth] using room)
      exact ⟨.notT a x p (.notF a y (liftRead q b) t.val),
        congrArg (fun z => CutTree.notT a (.notF a z)) t.property⟩
    case conj a b =>
      let x := newRole C l 0
      let y := newRole C l 1
      let D : Frame := ⟨x,pos a⟩::⟨y,pos b⟩::C
      let u := newRole D r 0
      let v := newRole D r 1
      have h : max (idDepth a) (idDepth b) < n := by simpa [idDepth] using room
      let t := ih (C:=⟨u,neg a⟩::D) (l:=x) (r:=u) ⟨1,rfl⟩ ⟨0,rfl⟩ (and_wf w).1
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
      let z := ih (C:=⟨v,neg b⟩::D) (l:=y) (r:=v) ⟨2,rfl⟩ ⟨0,rfl⟩ (and_wf w).2
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)
      refine ⟨.andT a b x y p (.andF a b u v (liftRead (liftRead q _) _) t.val z.val),?_⟩
      rw [Full.ITree.erase,Full.ITree.erase,t.property,z.property]
      rfl
    case all s a =>
      let i := bound (bracket C)
      let v := E.p s i
      let f := E.plug v 0 a
      let x := newRole C r 0
      let y := newRole C l 1
      let b : Row := ⟨x,neg f⟩
      let d : Row := ⟨y,pos f⟩
      have wt : OK k [] v (.obj s) := .p (all_wf w).1
      have dlt : idDepth f < n := by
        rw [show idDepth f = idDepth a from idDepth_open (all_wf w).2 v 0]
        simpa [idDepth] using room
      let t := ih (C:=d::b::C) (l:=y) (r:=x) ⟨0,rfl⟩ ⟨1,rfl⟩
        (opened (all_wf w).2 wt) dlt
      exact ⟨.fresh s a i x q (Nat.le_refl _) (.allT s a v y (liftRead p b) wt.check t.val),
        congrArg (fun z => CutTree.fresh s a i (.allT s a v z)) t.property⟩
    all_goals exfalso; cases w

#print axioms exactId

end StockSponsor.Live.Display


/-!
**Search terms** · provenance of terminal arithmetic reads | unrecoverable
slot erasure | retain the exact ILine | identity of bottom occurrence

The eager printer forgets slots at a terminal arithmetic or bottom
action. Retain the indexed proof produced by the instruction which
emits that action. This never searches the bracket for a matching row.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLazyShellLocal (Thin.front Thin.drop Thin.rotate Thin.rehost)
open StockScopeReady (transport rebase)
open StockSponsor.Live.Eager (same pick expandId)
variable {l : Role}

variable {n : Nat}

def Tip : Action k C → Type
  | .done t _ => Real k C t
  | _ => Unit

def tipP (p : PCore k C a) (q : Read C r (neg a)) : Tip (emitPosCore p q) := by
  cases p
  case line d => exact ⟨.clashE d q,rfl⟩
  all_goals exact ()

def tipN (p : Read C r (pos a)) (q : NCore k C a) : Tip (emitNegCore p q) := by
  cases q
  case stop => exact ⟨.bot p,rfl⟩
  all_goals exact ()

def tipBetaP (p : Read C r (pos a)) (e : rootBeta a = some x)
    (q : Value k C (neg b)) (z : Zig rootBeta x b n) :
    Tip (exposeBetaT p e q z) := by
  unfold exposeBetaT
  obtain ⟨s,body,t,rfl,rfl⟩ := betaHead e
  exact ()

def tipBetaN (q : Read C r (neg b)) (e : rootBeta b = some y)
    (p : Value k C (pos a)) (z : Zig rootBeta a y n) :
    Tip (exposeBetaF q e p z) := by
  unfold exposeBetaF
  obtain ⟨s,body,t,rfl,rfl⟩ := betaHead e
  exact ()

def tipPair (p : PCore k C a) (q : NCore k C a) : Tip (coreToCore p q) := by
  cases p <;> cases q <;> exact ()

def tipBoth {i j : Nat} (p : Read C l (pos a)) (q : Read C r (neg b))
    (x : Path rootBeta a t i) (y : Path rootBeta b t j) :
    Tip (neutralPaths (k:=k) p q x y) := by
  cases x with
  | nil =>
    cases y with
    | nil => exact ()
    | cons => exact tipBetaN _ _ _ _
  | cons => exact tipBetaP _ _ _ _

def tipLeft (p : PCore k C a) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) : Tip (coreToNeutral p q z) := by
  unfold coreToNeutral
  obtain ⟨⟨_,path⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases path with
  | nil => exact tipP p q
  | cons e s => exact tipBetaN q e _ _

def tipRight (p : Read C l (pos a)) (q : NCore k C b)
    (z : Zig rootBeta a b n) : Tip (neutralToCore p q z) := by
  unfold neutralToCore
  obtain ⟨⟨_,path⟩,_⟩ := z.toRigid q.rigid
  cases path with
  | nil => exact tipN p q
  | cons e s => exact tipBetaP p e _ _

def tipHeads (p : PHead k C a) (q : NHead k C b) (z : Zig rootBeta a b n) :
    Tip (heads p q z) := by
  cases p with
  | neutral hp =>
    cases q with
    | neutral hn => exact tipBoth hp hn z.valley.left z.valley.right
    | negOut => exact ()
    | core w => exact tipRight hp w z
  | suspend | posOut | specOut => exact ()
  | core pc =>
    cases q with
    | neutral hn => exact tipLeft pc hn z
    | negOut => exact ()
    | core nc =>
      unfold heads
      have same := rigidEq z pc.rigid nc.rigid
      cases same
      exact tipPair pc nc

def retain (c : Cmd k C) : Tip (StockReadyAll.step c) := by
  cases c with
  | exec p _ => cases p <;> exact ()
  | arith d _ _ => cases d <;> exact ()
  | retLine d j =>
    cases j
    case refute x => exact ⟨.impossible x d,rfl⟩
    all_goals exact ()
  | play p q z =>
    exact tipHeads (signedView p).head (signedView q).head
      (appendZig (appendZig (signedView p).path z) (reverseZig (signedView q).path))

/-- The two eager reductions, including the terminal instruction's
exact indexed payload in the first case. -/
inductive Recorded (k : Nat) (C : Frame) :
    Cmd k C → (a : Action k C) → Tip a → Prop where
  | ready (c : Cmd k C) : Recorded k C c (StockReadyAll.step c) (retain c)
  | eta {F : Frame} {a : E} {l r : Role} (p : Read F l (pos a)) (q : Read F r (neg a))
      {t : SourceTree k (Eager.twin l r a)} (g : Env k C F) :
      Eager.Eta k l r t → Recorded k C (.exec (.thin (pick p q) t) g)
        (.go (.play (g.read p) (g.read q) (.nil a))) ()

theorem keepTip {c : Cmd k C} {a : Action k C} (d : Eager.Redex k C c a) :
    ∃ u, Recorded k C c a u := by
  cases d with
  | ready => exact ⟨_,.ready _⟩
  | eta p q g h => exact ⟨_,.eta p q g h⟩

theorem Recorded.forget {c : Cmd k C} {a : Action k C} {u : Tip a}
    (d : Recorded k C c a u) : Eager.Redex k C c a := by
  cases d with
  | ready => exact .ready _
  | eta p q g h => exact .eta p q g h

#print axioms retain
#print axioms keepTip

end StockSponsor.Live.Display


/-!
**Search terms** · proof denotation at every prefix | residual indexed
cut proof | ordinary proof context | exact cut free endpoint | tip

The display of an administrative link is the identity context.
All logical links keep the actual reads. The display of a leaf is
fixed when it is created. Neither advancing another branch nor proving
that the printer is correct permits rewriting this leaf again.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

def unary (l : Link k C D) (t : SourceTree k D) : SourceTree k C :=
  match l with
  | .pass => t
  | .andT a b i j h => .andT a b i j h t
  | .fresh s a n i h e => .fresh s a n i h e t
  | .betaT s a u i h => .betaT s a u i h t
  | .betaF s a u i h => .betaF s a u i h t
  | .notT a i h => .notT a i h t
  | .notF a i h => .notF a i h t
  | .allT s a u i h e => .allT s a u i h e t

def binary (l : Fork C D F) (p : SourceTree k D) (q : SourceTree k F) : SourceTree k C :=
  match l with
  | .andF a b i j h => .andF a b i j h p q

theorem unary_erase (l : Link k C D) {t : SourceTree k D} {u : Tree}
    (h : t.erase = embed u) : (unary l t).erase = embed (l.plug u) := by
  cases l <;> simp only [unary,Full.ITree.erase,Link.plug,h,embed,id]

theorem binary_erase (l : Fork C D F) {p : SourceTree k D} {q : SourceTree k F} {u v : Tree}
    (h : p.erase = embed u) (e : q.erase = embed v) :
    (binary l p q).erase = embed (l.plug u v) := by
  cases l <;> simp only [binary,Full.ITree.erase,Fork.plug,h,e,embed]

inductive Shows (hk : 1 < k) : {C : Frame} → Board k C → SourceTree k C → Prop where
  | pending {C : Frame} (c : Cmd k C) (h : Legal c) : Shows hk (.port c) (readback hk c h)
  | closed {C : Frame} (l : Close k C) {t : SourceTree k C} :
      t.erase = embed l.plug → Shows hk (.leaf l) t
  | unary {C D : Frame} (l : Link k C D) {p : Board k D} {t : SourceTree k D} : Shows hk p t →
      Shows hk (.wrap l p) (Display.unary l t)
  | binary {C D F : Frame} (l : Fork C D F) {p : Board k D} {q : Board k F} {t : SourceTree k D} {u : SourceTree k F} : Shows hk p t → Shows hk q u →
      Shows hk (.fork l p q) (Display.binary l t u)

theorem Shows.last {p : Board k C} {t : SourceTree k C} (d : Shows hk p t)
    (w : typed k (bracket C)) (e : p.todo = []) :
    t.erase = embed (p.finish w e).val := by
  induction d with
  | pending => contradiction
  | closed _ h => exact h
  | unary l _ ih => exact unary_erase l (ih (l.down w) e)
  | binary l _ _ ih jh =>
    exact binary_erase l (ih (l.down w).1 (List.append_eq_nil_iff.mp e).1)
      (jh (l.down w).2 (List.append_eq_nil_iff.mp e).2)

/-- Local proof that replaces a focused command. Every unresolved child
is the readback of that very operand. All reads on a finished command
are supplied by the actual terminal instruction. -/
def replacement (hk : 1 < k) (w : typed k (bracket C)) (a : Action k C)
    (h : Preserved a) (u : Tip a) : SourceTree k C :=
  match a with
  | .go p => readback hk p h
  | .andT a b i j r p => .andT a b i j r (readback hk p h)
  | .andF a b i j r p q => .andF a b i j r (readback hk p h.1) (readback hk q h.2)
  | .fresh s a n i r e p => .fresh s a n i r e (readback hk p h)
  | .notT a i r p => .notT a i r (readback hk p h)
  | .notF a i r p => .notF a i r (readback hk p h)
  | .allT s a t i r e p => .allT s a t i r e (readback hk p h)
  | .betaT s a t i r p => .betaT s a t i r (readback hk p h)
  | .betaF s a t i r p => .betaF s a t i r (readback hk p h)
  | .done .. => u.val
  | .identity (a:=a) p q => (exactId (idDepth a+1) p q (w _ p.mem) (Nat.lt_succ_self _)).val

theorem replace_shows (hk : 1 < k) (w : typed k (bracket C)) (a : Action k C)
    (h : Preserved a) (u : Tip a) : Shows hk (expose a) (replacement hk w a h u) := by
  cases a with
  | go => exact .unary .pass (.pending _ h)
  | andT a b i j r => exact .unary (.andT a b i j r) (.pending _ h)
  | andF a b i j r => exact .binary (.andF a b i j r) (.pending _ h.1) (.pending _ h.2)
  | fresh s a n i r e => exact .unary (.fresh s a n i r e) (.pending _ h)
  | notT a i r => exact .unary (.notT a i r) (.pending _ h)
  | notF a i r => exact .unary (.notF a i r) (.pending _ h)
  | allT s a t i r e => exact .unary (.allT s a t i r e) (.pending _ h)
  | betaT s a t i r => exact .unary (.betaT s a t i r) (.pending _ h)
  | betaF s a t i r => exact .unary (.betaF s a t i r) (.pending _ h)
  | done t e => exact .closed (.done t e) u.property
  | @identity r l a p q =>
    exact .closed (.identity p q) (exactId (idDepth a+1) p q (w _ p.mem) (Nat.lt_succ_self _)).property

#print axioms Shows.last
#print axioms replace_shows

end StockSponsor.Live.Display
