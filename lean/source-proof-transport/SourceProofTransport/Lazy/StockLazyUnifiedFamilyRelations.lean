import SourceProofTransport.Lazy.StockLazyUnifiedCastPole

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)

abbrev CCell (R : Root) (k : Nat) := Cell (Code R k) k
abbrev CCmd (R : Root) (k : Nat) := Cmd (Code R k) k

/-- Kripke future uses actual ambient front-row extensions.  It does
not advance the source occurrence or duplicate a resource receipt. -/
inductive Future : Frame → Frame → Type where
  | id (C : Frame) : Future C C
  | snoc {C D : Frame} : Future C D → (row : Row) → Future C (row::D)

def Future.cell {R : Root} {k : Nat} {C D : Frame} {a : Signed}
    (r : Future C D) (v : CCell R k C a) : CCell R k D a :=
  match r with
  | .id _ => v
  | .snoc p row => (p.cell v).lift row

def Future.env {R : Root} {k : Nat} {C D F : Frame}
    (r : Future C D) (g : Env (Code R k) k C F) : Env (Code R k) k D F :=
  match r with
  | .id _ => g
  | .snoc p row => (p.env g).lift row

def Future.thenDo {C D B : Frame} (r : Future C D) (t : Future D B) : Future C B :=
  match t with
  | .id _ => r
  | .snoc p row => (r.thenDo p).snoc row

theorem Future.cell_comp {R : Root} {k : Nat} {C D B : Frame} {m : Signed}
    (r : Future C D) (t : Future D B) (x : CCell R k C m) :
    (r.thenDo t).cell x = t.cell (r.cell x) := by
  induction t with
  | id => rfl
  | snoc t row ih =>
    change ((r.thenDo t).cell x).lift row = _
    rw [ih]
    rfl

theorem Future.env_comp {R : Root} {k : Nat} {C D B F : Frame}
    (r : Future C D) (t : Future D B) (g : Env (Code R k) k C F) :
    (r.thenDo t).env g = t.env (r.env g) := by
  induction t with
  | id => rfl
  | snoc t row ih => change ((r.thenDo t).env g).lift row = _
                     rw [ih]; rfl

/-- A pole on actual commands, with only the exact local edges
needed here. One may instantiate the closure laws by W-ranking
certificates; neither the local laws nor validity of an open Code are
inferred solely from its type. -/
structure OrderedPole (R : Root) (k : Nat) (hk : 1 < k) where
  Accepts : {C : Frame} → CCmd R k C → Prop
  go : ∀ {C} {x y : CCmd R k C}, next hk x = .act (.go y) → Accepts y → Accepts x
  identity : ∀ {C A r l} {x : CCmd R k C}
    {p : Read C r (pos A)} {q : Read C l (neg A)},
    next hk x = .act (.identity p q) → Accepts x
  fresh : ∀ {C s a n r z} {x : CCmd R k C}
    {q : Read C r (neg (E.all s a))} {hf : bound (bracket C) ≤ n}
    {y : CCmd R k (⟨z,neg (E.plug (.p s n) 0 a)⟩::C)},
    next hk x = .act (.fresh s a n z q hf y) → Accepts y → Accepts x
  allT : ∀ {C s a t r z} {x : CCmd R k C}
    {q : Read C r (pos (E.all s a))} {ht : t.kind k [] = some (.obj s)}
    {y : CCmd R k (⟨z,pos (E.plug t 0 a)⟩::C)},
    next hk x = .act (.allT s a t z q ht y) → Accepts y → Accepts x

def samePlay {R : Root} {k : Nat} {C : Frame} {a : E}
    (p : CCell R k C (pos a)) (q : CCell R k C (neg a)) : CCmd R k C :=
  .play p q (.nil a)

/-- Inductive hypotheses from the actual evaluated body formula at each
instance. No abstract arbitrary witness can mint a typed q. -/
structure InstanceTests {R : Root} {k : Nat} {hk : 1 < k}
    (M : OrderedPole R k hk) (s : Nat) (a : E) where
  negative : ∀ {C : Frame} {t : E}, CCell R k C (neg (E.plug t 0 a)) → Prop
  lift : ∀ {C t} {q : CCell R k C (neg (E.plug t 0 a))} (row : Row),
    negative q → negative (q.lift row)
  reflect : ∀ {C t r} (h : Read C r (neg (E.plug t 0 a))), negative (.neutral h)
  neutralTest : ∀ {C t r} (h : Read C r (pos (E.plug t 0 a)))
    {q : CCell R k C (neg (E.plug t 0 a))},
    negative q → M.Accepts (samePlay (.neutral h) q)
  receive : ∀ {C t} {q : CCell R k C (neg (E.plug t 0 a))},
    negative q → negative (receivedNeg q (.nil (E.plug t 0 a)))

variable {R : Root} {k : Nat} {hk : 1 < k} {M : OrderedPole R k hk} {s : Nat} {a : E}

theorem InstanceTests.future {C D : Frame} {t : E} {q : CCell R k C (neg (E.plug t 0 a))}
    (X : InstanceTests M s a) (r : Future C D) (h : X.negative q) :
    X.negative (r.cell q) := by
  induction r with
  | id => exact h
  | snoc r row ih => exact X.lift row ih

def FamilyBody {C F : Frame} {old : Nat} {r : Role} (X : InstanceTests M s a)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
    (q : CCell R k D (neg (E.plug t 0 a))), X.negative q →
    M.Accepts (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

inductive ForallBase (X : InstanceTests M s a) : {C : Frame} →
    CCell R k C (pos (E.all s a)) → Prop where
  | neutral {C r} (h : Read C r (pos (E.all s a))) : ForallBase X (.neutral h)
  | family {C F old r} (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
      (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F) :
      FamilyBody X hf ha P g → ForallBase X (.family hf ha P g)

def ForallNeg {C : Frame} (X : InstanceTests M s a)
    (q : CCell R k C (neg (E.all s a))) : Prop :=
  ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos (E.all s a))),
    ForallBase X p → M.Accepts (samePlay p (w.cell q))

def ForallPos {C : Frame} (X : InstanceTests M s a)
    (p : CCell R k C (pos (E.all s a))) : Prop :=
  ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg (E.all s a))),
    ForallNeg X q → M.Accepts (samePlay (w.cell p) q)

theorem ForallBase.lift {C : Frame} {p : CCell R k C (pos (E.all s a))}
    {X : InstanceTests M s a} (h : ForallBase X p) (row : Row) :
    ForallBase X (p.lift row) := by
  cases h with
  | neutral r => exact .neutral (StockReadyMath.liftRead r row)
  | family hf ha P g body =>
    refine .family hf ha P (g.lift row) ?_
    intro B v t ht q good
    have work := body ((Future.snoc (.id _) row).thenDo v) ht q good
    simpa only [Future.env_comp,Future.env] using work

theorem ForallBase.future {C D : Frame} {p : CCell R k C (pos (E.all s a))}
    {X : InstanceTests M s a} (h : ForallBase X p) (w : Future C D) :
    ForallBase X (w.cell p) := by
  induction w with
  | id => exact h
  | snoc w row ih => exact ih.lift row

theorem generalize_test {C : Frame} {p : CCell R k C (pos (E.all s a))}
    {X : InstanceTests M s a} (h : ForallBase X p) : ForallPos X p :=
  fun w _q hq => hq (.id _) (w.cell p) (h.future w)

/-- Both positive tests matter. The neutral requires actual AllT then
a reflected instance; the family runs its guarded captured body. -/
theorem request_good {C : Frame} {t : E} (X : InstanceTests M s a)
    (ht : t.kind k [] = some (.obj s))
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : X.negative q) :
    ForallNeg X (.request t ht q) := by
  intro D w p hp
  have qg := X.future w hq
  have frozen : w.cell (R:=R) (.request (a:=a) t ht q) = .request t ht (w.cell q) := by
    clear hp p qg
    induction w with
    | id => rfl
    | snoc u r ih =>
      change (u.cell (.request (a:=a) t ht q)).lift r = .request t ht ((u.cell q).lift r)
      rw [ih]
      rfl
  rw [frozen]
  cases hp with
  | neutral h =>
    exact M.allT (actual_neutral_request hk h ht _) (X.neutralTest ⟨0,rfl⟩ (X.lift _ qg))
  | family hf ha P g callback =>
    exact M.go (selected_family hk hf ha P g ht _) (callback (.id _) ht _ qg)

/-- Actual Spec is not replacing its instance's negative continuation
by an arbitrary same-signed one; it carries receivedNeg. -/
theorem specialize_good {C : Frame} {t : E} (X : InstanceTests M s a)
    (ht : t.kind k [] = some (.obj s))
    (p : CCell R k C (pos (E.all s a))) (hp : ForallPos X p)
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : X.negative q) :
    M.Accepts (samePlay (.specOut t ht p) q) :=
  M.go (actual_any_project hk ht p q (.nil _))
    (hp (.id _) _ (request_good X ht (receivedNeg q (.nil _)) (X.receive hq)))

/-- A fully scoped family callback supports Fresh and same-name Spec;
the current reflected negative member and its real ambient lift are the
actual arguments, with no synthesized independent profile. -/
theorem fresh_reflect_good {C F : Frame} {old : Nat} {r z : Role}
    (X : InstanceTests M s a)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (q : Read C z (neg (E.all s a)))
    (ht : (E.p s (bound (bracket C))).kind k [] = some (.obj s))
    (body : FamilyBody X hf ha P g) :
    M.Accepts (samePlay (.family hf ha P g) (.neutral q)) := by
  apply M.fresh (uniform_family_covers_fresh hk hf ha P g q ht)
  exact body (.snoc (.id _) _) ht (.neutral ⟨0,rfl⟩) (X.reflect ⟨0,rfl⟩)

def Future.read {C D : Frame} {r : Role} {m : Signed} (w : Future C D)
    (h : Read C r m) : Read D r m :=
  match w with
  | .id _ => h
  | .snoc v b => StockReadyMath.liftRead (v.read h) b

theorem Future.neutral {C D : Frame} {r : Role} {m : Signed} (w : Future C D)
    (h : Read C r m) :
    w.cell (R:=R) (k:=k) (.neutral h) = .neutral (w.read h) := by
  induction w with
  | id => rfl
  | snoc v b ih =>
    change (v.cell (.neutral h)).lift b = _
    rw [ih]
    rfl

theorem reflect_forall_negative {C : Frame} {r : Role} (X : InstanceTests M s a)
    (h : Read C r (neg (E.all s a))) (hs : s < k) :
    ForallNeg X (.neutral h) := by
  intro D w p hp
  rw [Future.neutral]
  cases hp with
  | neutral h' =>
    exact M.identity (p:=h') (q:=w.read h) rfl
  | family hf ha P g body =>
    have ht : (E.p s (bound (bracket D))).kind k [] = some (.obj s) := (OK.p hs).check
    exact fresh_reflect_good X hf ha P g _ ht body

theorem Future.specOut {s : Nat} {a t : E} {C D : Frame} (w : Future C D)
    (ht : t.kind k [] = some (.obj s)) (p : CCell R k C (pos (E.all s a))) :
    w.cell (.specOut t ht p) = .specOut t ht (w.cell p) := by
  induction w with
  | id => rfl
  | snoc v b ih =>
    change (v.cell (.specOut t ht p)).lift b = _
    rw [ih]
    rfl

theorem specialize_hereditary {C : Frame} {t : E} (X : InstanceTests M s a)
    (ht : t.kind k [] = some (.obj s))
    (p : CCell R k C (pos (E.all s a))) (hp : ForallPos X p) :
    ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg (E.plug t 0 a))),
      X.negative q → M.Accepts (samePlay (w.cell (.specOut t ht p)) q) := by
  intro D w q good
  rw [Future.specOut]
  refine specialize_good X ht (w.cell p) ?_ q good
  intro B v q hq
  rw [←Future.cell_comp]

  exact hp (w.thenDo v) q hq

#print axioms specialize_hereditary
#print axioms reflect_forall_negative
#print axioms generalize_test
#print axioms request_good
#print axioms specialize_good
#print axioms fresh_reflect_good
end StockLazyUnifiedFront.ScopeCredit

