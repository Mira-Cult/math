import SourceProofTransport.Lazy.StockLazyUnifiedSemanticAllT

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badPositive)
open ScopedSem (Algebra Objects eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

def liftPCore {C : Frame} {a : E} (p : PCore (Code R k) k C a) (row : Row) :
    PCore (Code R k) k (row::C) a :=
  match p with
  | .pair u v => .pair (u.lift row) (v.lift row)
  | .family hf ha P g => .family hf ha P (g.lift row)
  | .deny q => .deny (q.lift row)
  | .line d => .line (StockReadyAll.lineLift d row)

theorem liftPCore_value {C : Frame} {a : E} (p : PCore (Code R k) k C a) (row : Row) :
    p.value.lift row = (liftPCore p row).value := by cases p <;> rfl

/-- A fixed candidate universe over *actual positive heads*. A value
test can be restricted by the actual dependent expression type,
without looking up any operand by printed formula. -/
structure CoreTests (R : Root) (k : Nat) where
  admits : ∀ {C a}, PCore (Code R k) k C a → Prop
  lift : ∀ {C a} {p : PCore (Code R k) k C a} (row : Row),
    admits p → admits (liftPCore p row)

inductive CoreBase (X : CoreTests R k) (a : E) :
    {C : Frame} → CCell R k C (pos a) → Prop where
  | neutral {C r} (h : Read C r (pos a)) : CoreBase X a (.neutral h)
  | core {C} (p : PCore (Code R k) k C a) :
      X.admits p → CoreBase X a p.value

def CoreTests.at (X : CoreTests R k) (a : E) : Bases R k a where
  good := CoreBase X a
  lift := by
    intro C p row h
    cases h with
    | neutral r => exact .neutral (StockReadyMath.liftRead r row)
    | core p linked =>
      rw [liftPCore_value]
      exact .core _ (X.lift row linked)
  neutral := CoreBase.neutral
  shape := by
    intro C p h
    cases h with
    | neutral read => exact .inl ⟨_,read,rfl⟩
    | core p h => exact .inr ⟨p,rfl⟩

def rejectCores (R : Root) (k : Nat) : CoreTests R k :=
  ⟨fun _ => False,fun _ h => False.elim h⟩

def eqCores (R : Root) (k : Nat) : CoreTests R k where
  admits p := match p with | .line _ => True | _ => False
  lift := by intro C a p row h; cases p <;> exact h

def negCores (X : CoreTests R k) : CoreTests R k where
  admits := fun {_ a} p =>
    match a,p with
    | .neg b,.deny q => Neg (hk:=hk) (X.at b) q
    | _,_ => False
  lift := by
    intro C a p row h
    cases p with
    | deny q => exact neg_future h (.snoc (.id _) row)
    | _ => exact h

def andCores (X Y : CoreTests R k) : CoreTests R k where
  admits := fun {_ a} p =>
    match a,p with
    | .conj b c,.pair q r => Pos (hk:=hk) (X.at b) q ∧ Pos (hk:=hk) (Y.at c) r
    | _,_ => False
  lift := by
    intro C a p row h
    cases p with
    | pair q r => exact ⟨pos_future h.1 (.snoc (.id _) row),pos_future h.2 (.snoc (.id _) row)⟩
    | _ => exact h

theorem neg_core_agrees (X : CoreTests R k) {C : Frame} {a : E}
    (p : CCell R k C (pos (.neg a))) :
    ((negCores (hk:=hk) X).at (.neg a)).good p ↔ (notBases (hk:=hk) (X.at a)).good p := by
  constructor
  · intro h
    change CoreBase (negCores (hk:=hk) X) (.neg a) p at h
    cases h with
    | neutral h => exact .neutral h
    | core q h => cases q with | deny q => exact .deny h
  · intro h
    change NotBase (hk:=hk) (X.at a) p at h
    cases h with
    | neutral h => exact .neutral h
    | @deny q h => exact CoreBase.core (X:=negCores (hk:=hk) X) (.deny q) h

theorem and_core_agrees (X Y : CoreTests R k) {C : Frame} {a b : E}
    (p : CCell R k C (pos (.conj a b))) :
    ((andCores (hk:=hk) X Y).at (.conj a b)).good p ↔
      (andBases (hk:=hk) (X.at a) (Y.at b)).good p := by
  constructor
  · intro h
    change CoreBase (andCores (hk:=hk) X Y) (.conj a b) p at h
    cases h with
    | neutral h => exact .neutral h
    | core q h => cases q with | pair q r => exact .pair h.1 h.2
  · intro h
    change AndBase (hk:=hk) (X.at a) (Y.at b) p at h
    cases h with
    | neutral h => exact .neutral h
    | @pair p q h j => exact CoreBase.core (X:=andCores (hk:=hk) X Y) (.pair p q) ⟨h,j⟩

abbrev Obj (R : Root) (k s : Nat) := ScopedSem.D (CoreTests R k) s

/-- All at sort s is a functional candidate family over D_s. Its
predicate calls only the supplied interpretation G on the actual
object d, not the evaluation of All or an accessibility oracle. -/
def FamilyCheck {s old : Nat} (G : Obj R k s → CoreTests R k)
    {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
      (d : Obj R k s), ScopedSem.tag s d = t →
    ∀ q : CCell R k D (neg (E.plug t 0 a)),
      Neg (hk:=hk) ((G d).at (E.plug t 0 a)) q →
      accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

def allCoreTest {s : Nat} (G : Obj R k s → CoreTests R k) {C a}
    (p : PCore (Code R k) k C a) : Prop :=
  match a,p with
  | .all u _b,.family hf ha P g =>
    if same : u = s then FamilyCheck (hk:=hk) (same.symm ▸ G) hf ha P g else False
  | _,_ => False

def allCores {s : Nat} (G : Obj R k s → CoreTests R k) : CoreTests R k where
  admits := allCoreTest (hk:=hk) G
  lift := by
    intro C a p row h
    cases p with
    | family hf ha P g =>
      change allCoreTest (hk:=hk) G (.family hf ha P g) at h
      simp only [liftPCore,allCoreTest] at h ⊢
      split at h
      · rename_i same
        simp only [same,↓reduceDIte]
        intro D w t ht d exact q good
        have run := h ((Future.snoc (.id _) row).thenDo w) ht d exact q good
        simpa only [Future.env_comp,Future.env] using run
      · contradiction
    | _ => exact h

/-- Some k+1 sorts may be present in the finite type parameter;
logical candidates and their typing proofs do not enlarge U. -/
def orderedAlgebra (R : Root) (k : Nat) (hk : 1 < k) : Algebra (CoreTests R k) where
  bot := rejectCores R k
  eq := fun _ _ => eqCores R k
  not := negCores (hk:=hk)
  and := andCores (hk:=hk)
  all := fun _ G => allCores (hk:=hk) G
  atom := fun _ _ => rejectCores R k

theorem generated_family {s old : Nat} {C F : Frame} {a : E} {r : Role}
    (G : Obj R k s → CoreTests R k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (fromSource : FamilyCheck (hk:=hk) G hf ha P g) :
    Pos (hk:=hk) ((allCores (hk:=hk) G).at (E.all s a)) (.family hf ha P g) := by
  apply basis_pos
  apply CoreBase.core (.family hf ha P g)
  change allCoreTest (hk:=hk) G (.family hf ha P g)
  simp only [allCoreTest,↓reduceDIte]
  intro D w t ht d htag q hq
  exact fromSource w ht d htag q hq

theorem actual_object_request {s : Nat} {C : Frame} {a t : E}
    (G : Obj R k s → CoreTests R k)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : ScopedSem.tag s d = t)
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : Neg (hk:=hk) ((G d).at (E.plug t 0 a)) q) :
    Neg (hk:=hk) ((allCores (hk:=hk) G).at (E.all s a)) (.request t ht q) := by
  have frozen : ∀ {D : Frame} (w : Future C D),
      w.cell (R:=R) (.request (a:=a) t ht q) = .request t ht (w.cell q) := by
    intro D w
    induction w with
    | id => rfl
    | snoc w row ih =>
      change (w.cell (.request (a:=a) t ht q)).lift row = _
      rw [ih]
      rfl
  intro D w p admitted
  rw [frozen w]
  change CoreBase (allCores (hk:=hk) G) (E.all s a) p at admitted
  cases admitted with
  | neutral n =>
    intro bad
    exact False.elim (badPositive bad _ n.mem)
  | core p admitted =>
    cases p with
    | family hf ha P g =>
      change allCoreTest (hk:=hk) G (.family hf ha P g) at admitted
      simp only [allCoreTest,↓reduceDIte] at admitted
      exact accessible_go hk (selected_family hk hf ha P g ht _)
        (admitted (.id _) ht d tagged _ (neg_future hq w))

/-- The actual Spec bridge, using the one scoped semantic object
selected by the caller, not an arbitrary member of the sort. -/
theorem actual_object_spec {s : Nat} {C : Frame} {a t : E}
    (G : Obj R k s → CoreTests R k)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : ScopedSem.tag s d = t)
    (p : CCell R k C (pos (E.all s a)))
    (hp : Pos (hk:=hk) ((allCores (hk:=hk) G).at (E.all s a)) p) :
    Pos (hk:=hk) ((G d).at (E.plug t 0 a)) (.specOut t ht p) := by
  intro D w q good
  rw [Future.specOut]
  apply accessible_go hk (actual_any_project hk ht _ q (.nil _))
  exact hp w _ (actual_object_request G ht d tagged _
    (negative_receive good))

#print axioms orderedAlgebra
#print axioms generated_family
#print axioms actual_object_spec
end StockLazyUnifiedFront.ScopeCredit

