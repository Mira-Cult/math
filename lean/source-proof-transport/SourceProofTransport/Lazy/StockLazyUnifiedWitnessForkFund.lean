import SourceProofTransport.Lazy.StockLazyUnifiedEigenCollarFund
import SourceProofTransport.Lazy.StockLazyUnifiedGuardMaterialQuote

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyUnifiedGuardPublish (GuardBody)

variable {R : Root} {k : Nat} {hk : 1 < k}

def orderedInstances {s : Nat} {A : E}
    (B : (t : E) → Bases R k (E.plug t 0 A))
    (reflection : ∀ {C t r} (h : Read C r (neg (E.plug t 0 A))),
      Neg (hk:=hk) (B t) (.neutral h)) :
    InstanceTests (badOrderedPole R k hk) s A where
  negative := fun {_C t} q => Neg (hk:=hk) (B t) q
  lift := fun row h => neg_future h (.snoc (.id _) row)
  reflect := reflection
  neutralTest := fun {_ _ _} read {_} h => h (.id _) _ ((B _).neutral read)
  receive := negative_receive

def forallBases {s : Nat} {a : E} (X : InstanceTests (badOrderedPole R k hk) s a) :
    Bases R k (E.all s a) where
  good := ForallBase X
  lift := fun b h => h.lift b
  neutral := ForallBase.neutral
  shape := by
    intro C p h
    cases h with
    | neutral read => exact Or.inl ⟨_,read,rfl⟩
    | family hf ha P g body => exact Or.inr ⟨.family hf ha P g,rfl⟩

theorem Future.closure {a : E} {C D F : Frame} {r : Role} (w : Future C D)
    (P : Code R k (⟨r,neg a⟩::F)) (g : Env (Code R k) k C F) :
    w.cell (.clos P g) = .clos P (w.env g) := by
  induction w with
  | id => rfl
  | snoc vs row ih =>
    change (vs.cell (.clos P g)).lift row = _
    rw [ih]
    rfl

theorem closure_candidate {a : E} {C F : Frame} {r : Role} (A : Bases R k a)
    (P : Code R k (⟨r,neg a⟩::F)) (g : Env (Code R k) k C F)
    (bodyIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)),
      Neg (hk:=hk) A q → accessible hk (.exec P (.cons q (w.env g)))) :
    Pos (hk:=hk) A (.clos P g) := by
  intro D w q good
  rw [Future.closure]
  exact accessible_go hk (actual_handed_closure hk P (w.env g) q (.nil a))
    (bodyIH w (receivedNeg q (.nil a)) (negative_receive good))

/-- Ordered canonical guard field and actual body field both have
their own child IH. There is no equality-on-sign or donor duplication. -/
theorem andF_head_fund {a b : E} {C F : Frame} {i l r : Role}
    (A : Bases R k a) (B : Bases R k b) (code : Code R k F)
    (h : Read F i (neg (.conj a b)))
    (L : Code R k (⟨l,neg a⟩::F)) (T : Code R k (⟨r,neg b⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.andF a b l r h L T))
    (came : Neg (hk:=hk) (andBases (hk:=hk) A B) (g.read h))
    (leftIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)),
      Neg (hk:=hk) A q → accessible hk (.exec L (.cons q (w.env g))))
    (rightIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg b)),
      Neg (hk:=hk) B q → accessible hk (.exec T (.cons q (w.env g)))) :
    accessible hk (.exec code g) := by
  let pair := Cell.pair (.clos L g) (.clos T g)
  have base : AndBase (hk:=hk) A B pair :=
    .pair (closure_candidate A L g leftIH) (closure_candidate B T g rightIH)
  apply accessible_go hk (y:=samePlay pair (g.read h))
  · rw [next,actual]; rfl
  · exact came (.id _) pair base

theorem guarded_leaf_fund {C F D : Frame}
    (code : Code R k D) (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D)
    (actual : revealHead hk code = .guard g m)
    (selectedReadyIH : ∀ b : GuardBody g,
      (∃ p : Tree, b.body.erase = StockLogicalBase.embed p ∧
        guardMaterialPreview g.aperture.source = some (StockNumberProfileCore.cost p)) →
      accessible hk (b.resume m e)) :
    accessible hk (.exec code e) := by
  apply advance_guard_accessible hk g m e
  · rw [next,actual]
  · intro b
    exact selectedReadyIH b (issuedMaterialPreview b)

#print axioms orderedInstances
#print axioms andF_head_fund
#print axioms guarded_leaf_fund
end StockLazyUnifiedFront.ScopeCredit

