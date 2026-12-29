import SourceProofTransport.Lazy.StockLazyUnifiedOriginalEigenQuote

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badRoof badPositive)
open StockReadyMath (Zig rootBeta)

variable {R : Root} {k : Nat} {hk : 1 < k}

structure Bases (R : Root) (k : Nat) (a : E) where
  good : ∀ {C}, CCell R k C (pos a) → Prop
  lift : ∀ {C p} (row : Row), @good C p → good (p.lift row)
  neutral : ∀ {C r} (h : Read C r (pos a)), good (.neutral h)
  shape : ∀ {C p}, @good C p →
    (∃ (r : Role) (q : Read C r (pos a)), p = .neutral q) ∨
      ∃ q : PCore (Code R k) k C a, p = q.value

def Neg {a : E} (B : Bases R k a) {C : Frame} (q : CCell R k C (neg a)) : Prop :=
  ∀ {D} (w : Future C D) (p : CCell R k D (pos a)),
    B.good p → accessible hk (samePlay p (w.cell q))

def Pos {a : E} (B : Bases R k a) {C : Frame} (p : CCell R k C (pos a)) : Prop :=
  ∀ {D} (w : Future C D) (q : CCell R k D (neg a)),
    Neg (hk:=hk) B q → accessible hk (samePlay (w.cell p) q)

theorem Bases.future {a : E} {C D : Frame} (B : Bases R k a) (w : Future C D)
    {p : CCell R k C (pos a)} (h : B.good p) : B.good (w.cell p) := by
  induction w with
  | id => exact h
  | snoc w row ih => exact B.lift row ih

theorem basis_pos {a : E} {C : Frame} {B : Bases R k a} {p : CCell R k C (pos a)}
    (h : B.good p) : Pos (hk:=hk) B p :=
  fun w _q good => good (.id _) _ (B.future w h)

theorem neg_future {a : E} {C D : Frame} {B : Bases R k a} {q : CCell R k C (neg a)}
    (h : Neg (hk:=hk) B q) (w : Future C D) : Neg (hk:=hk) B (w.cell q) := by
  intro E v p hp
  rw [← Future.cell_comp]
  exact h (w.thenDo v) p hp

theorem pos_future {a : E} {C D : Frame} {B : Bases R k a} {p : CCell R k C (pos a)}
    (h : Pos (hk:=hk) B p) (w : Future C D) : Pos (hk:=hk) B (w.cell p) := by
  intro E v q hq
  rw [← Future.cell_comp]
  exact h (w.thenDo v) q hq

theorem accessible_same_next {C : Frame} {x y : CCmd R k C}
    (eq : next hk x = next hk y) (h : accessible hk y) : accessible hk x := by
  intro old
  constructor
  intro v edge
  apply (h old).inv
  rcases v with ⟨D,v,good⟩
  unfold Earlier at edge ⊢
  cases edge with
  | action a actual => exact .action a (eq.symm.trans actual)
  | theory p actual pub => exact .theory p (eq.symm.trans actual) pub
  | guard actual pub => exact .guard (eq.symm.trans actual) pub

theorem Future.cast_positive_nil {C D : Frame} {a : E} (w : Future C D)
    (p : CCell R k C (pos a)) :
    w.cell (.castP (.nil a) p) = .castP (.nil a) (w.cell p) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.castP (.nil a) p)).lift row = _
    rw [ih]
    rfl

theorem pos_cast_nil {a : E} {C : Frame} {B : Bases R k a} {p : CCell R k C (pos a)}
    (h : Pos (hk:=hk) B p) : Pos (hk:=hk) B (.castP (.nil a) p) := by
  intro D w q hq
  rw [Future.cast_positive_nil]
  exact accessible_same_next (cast_positive_exact hk (w.cell p) q (.nil a) (.nil a)) (h w q hq)

inductive NotBase {a : E} (B : Bases R k a) :
    {C : Frame} → CCell R k C (pos (.neg a)) → Prop where
  | neutral {C r} (h : Read C r (pos (.neg a))) : NotBase B (.neutral h)
  | deny {C} {q : CCell R k C (neg a)} : Neg (hk:=hk) B q → NotBase B (.deny q)

def notBases {a : E} (B : Bases R k a) : Bases R k (.neg a) where
  good := NotBase (hk:=hk) B
  lift := by
    intro C p row h
    cases h with
    | neutral r => exact .neutral (StockReadyMath.liftRead r row)
    | deny h => exact .deny (neg_future h (.snoc (.id _) row))
  neutral := NotBase.neutral
  shape := by
    intro C p h
    cases h with
    | neutral r => exact Or.inl ⟨_,r,rfl⟩
    | @deny q _ => exact Or.inr ⟨.deny q,rfl⟩

theorem Future.affirm {a : E} {C D : Frame} (w : Future C D) (p : CCell R k C (pos a)) :
    w.cell (.affirm p) = .affirm (w.cell p) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.affirm p)).lift row = _
    rw [ih]
    rfl

theorem affirm_candidate {a : E} {C : Frame} {B : Bases R k a} {p : CCell R k C (pos a)}
    (h : Pos (hk:=hk) B p) : Neg (hk:=hk) (notBases (hk:=hk) B) (.affirm p) := by
  intro D w test good
  rw [Future.affirm]
  change NotBase (hk:=hk) B test at good
  cases good with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | deny deny =>
    exact accessible_go hk rfl (pos_future h w (.id _) _ deny)

theorem Future.negOut {a : E} {C D : Frame} (w : Future C D)
    (p : CCell R k C (pos (.neg a))) : w.cell (.negOut p) = .negOut (w.cell p) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.negOut p)).lift row = _
    rw [ih]
    rfl

theorem notT_candidate {a : E} {C : Frame} {B : Bases R k a}
    {p : CCell R k C (pos (.neg a))} (h : Pos (hk:=hk) (notBases (hk:=hk) B) p) :
    Neg (hk:=hk) B (.negOut p) := by
  intro D w test good
  rw [Future.negOut]
  have frame : Pos (hk:=hk) (notBases (hk:=hk) B) (w.cell p) := pos_future h w
  have arg : Neg (hk:=hk) (notBases (hk:=hk) B) (.affirm (.castP (.nil a) test)) :=
    affirm_candidate (pos_cast_nil (basis_pos (hk:=hk) good))
  have later := frame (.id _) _ arg
  have execute : next hk (samePlay test (.negOut (w.cell p))) =
      .act (.go (samePlay (w.cell p) (.affirm (.castP (.nil a) test)))) := by
    rcases B.shape good with ⟨r,q,rfl⟩ | ⟨q,rfl⟩
    · rfl
    · cases q <;> rfl
  exact accessible_go hk execute later

inductive AndBase {a b : E} (A : Bases R k a) (B : Bases R k b) :
    {C : Frame} → CCell R k C (pos (.conj a b)) → Prop where
  | neutral {C r} (h : Read C r (pos (.conj a b))) : AndBase A B (.neutral h)
  | pair {C} {p : CCell R k C (pos a)} {q : CCell R k C (pos b)} :
      Pos (hk:=hk) A p → Pos (hk:=hk) B q → AndBase A B (.pair p q)

def andBases {a b : E} (A : Bases R k a) (B : Bases R k b) : Bases R k (.conj a b) where
  good := AndBase (hk:=hk) A B
  lift := by
    intro C p row h
    cases h with
    | neutral r => exact .neutral (StockReadyMath.liftRead r row)
    | pair p q => exact .pair (pos_future p (.snoc (.id _) row)) (pos_future q (.snoc (.id _) row))
  neutral := AndBase.neutral
  shape := by
    intro C p h
    cases h with
    | neutral h => exact Or.inl ⟨_,h,rfl⟩
    | @pair p q _ _ => exact Or.inr ⟨.pair p q,rfl⟩

theorem Future.split {a b : E} {C D F : Frame} {l r : Role} (w : Future C D)
    (K : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : Env (Code R k) k C F) :
    w.cell (.split K g) = .split K (w.env g) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.split K g)).lift row = _
    rw [ih]
    rfl

/-- The actual split places the G operand before the B operand,
in their original indexed rows, while keeping the old lexical suffix. -/
theorem split_candidate {a b : E} {C F : Frame} {l r : Role}
    (A : Bases R k a) (B : Bases R k b)
    (K : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : Env (Code R k) k C F)
    (body : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a))
      (q : CCell R k D (pos b)), Pos (hk:=hk) A p → Pos (hk:=hk) B q →
      accessible hk (.exec K (.cons p (.cons q (w.env g))))) :
    Neg (hk:=hk) (andBases (hk:=hk) A B) (.split K g) := by
  intro D w p hp
  rw [Future.split]
  change AndBase (hk:=hk) A B p at hp
  cases hp with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | pair p q => exact accessible_go hk rfl (body w _ _ p q)

theorem andT_candidate {a b : E} {C F : Frame} {l r : Role}
    (A : Bases R k a) (B : Bases R k b)
    (K : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : Env (Code R k) k C F)
    (p : CCell R k C (pos (.conj a b))) (held : Pos (hk:=hk) (andBases (hk:=hk) A B) p)
    (body : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a))
      (q : CCell R k D (pos b)), Pos (hk:=hk) A p → Pos (hk:=hk) B q →
      accessible hk (.exec K (.cons p (.cons q (w.env g))))) :
    accessible hk (samePlay p (.split K g)) :=
  held (.id _) _ (split_candidate A B K g body)

def liftNCore {C : Frame} {a : E} (p : NCore (Code R k) k C a) (b : Row) :
    NCore (Code R k) k (b::C) a :=
  match p with
  | .split K g => .split K (g.lift b)
  | .request t h q => .request t h (q.lift b)
  | .affirm q => .affirm (q.lift b)
  | .takeLine K => .takeLine (K.lift b)
  | .stop => .stop

def liftNHead {C : Frame} {a : E} (p : NHead (Code R k) k C a) (b : Row) :
    NHead (Code R k) k (b::C) a :=
  match p with
  | .neutral h => .neutral (StockReadyMath.liftRead h b)
  | .negOut q => .negOut (q.lift b)
  | .core q => .core (liftNCore q b)

def liftNView {C : Frame} {a : E} (v : View (NHead (Code R k) k C) a) (row : Row) :
    View (NHead (Code R k) k (row::C)) a :=
  ⟨v.base,v.n,v.path,liftNHead v.head row⟩

theorem nHeadValue_lift {C : Frame} {a : E} (p : NHead (Code R k) k C a) (b : Row) :
    (p.value).lift b = (liftNHead p b).value := by
  cases p with
  | neutral => rfl
  | negOut => rfl
  | core q => cases q <;> rfl

def NegativeLiftLaw {C : Frame} {m : Signed} (p : CCell R k C m) (b : Row) : Prop :=
  match m,p with
  | .pos _,_ => True
  | .neg _,q => signedView (q.lift b) = liftNView (signedView q) b

theorem wholeNegativeLiftLaw {C : Frame} {m : Signed} (p : CCell R k C m) (b : Row) :
    NegativeLiftLaw p b := by
  cases p
  case neutral => cases m <;> first | exact True.intro | rfl
  case castN =>
    rename_i a' target n z q
    let finish := fun (v : View (NHead (Code R k) k (b::C)) a') =>
      (⟨v.base,_,StockReadyAll.appendZig v.path z,v.head⟩ : View (NHead (Code R k) k (b::C)) _)
    exact congrArg finish (wholeNegativeLiftLaw q b)
  all_goals first | exact True.intro | rfl
termination_by structural p

theorem nView_lift {C : Frame} {a : E} (p : CCell R k C (neg a)) (b : Row) :
    signedView (p.lift b) = liftNView (signedView p) b := wholeNegativeLiftLaw p b

theorem received_lift {C : Frame} {a : E} (p : CCell R k C (neg a)) (row : Row) :
    (receivedNeg p (.nil a)).lift row = receivedNeg (p.lift row) (.nil a) := by
  rw [received_diagonal,received_diagonal,nView_lift]
  change Cell.castN (signedView p).path ((signedView p).head.value.lift row) =
    Cell.castN (signedView p).path ((liftNHead (signedView p).head row).value)
  rw [nHeadValue_lift]

theorem Future.receive {C D : Frame} {a : E} (w : Future C D) (q : CCell R k C (neg a)) :
    w.cell (receivedNeg q (.nil a)) = receivedNeg (w.cell q) (.nil a) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (receivedNeg q (.nil a))).lift row = _
    rw [ih,received_lift]
    rfl

theorem negative_receive {C : Frame} {a : E} {B : Bases R k a} {q : CCell R k C (neg a)}
    (h : Neg (hk:=hk) B q) : Neg (hk:=hk) B (receivedNeg q (.nil a)) := by
  intro D w p hp
  rw [Future.receive]
  exact accessible_same_next (received_diagonal_next hk p (w.cell q) (.nil a)) (h w p hp)

theorem Future.posOut {a : E} {C D : Frame} (w : Future C D)
    (q : CCell R k C (neg (.neg a))) : w.cell (.posOut q) = .posOut (w.cell q) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.posOut q)).lift row = _
    rw [ih]
    rfl

theorem notF_candidate {a : E} {C : Frame} {B : Bases R k a}
    {q : CCell R k C (neg (.neg a))} (h : Neg (hk:=hk) (notBases (hk:=hk) B) q) :
    Pos (hk:=hk) B (.posOut q) := by
  intro D w n hn
  rw [Future.posOut]
  let delayed := receivedNeg n (.nil a)
  have step : next hk (samePlay (.posOut (w.cell q)) n) =
      .act (.go (samePlay (.deny delayed) (w.cell q))) := rfl
  exact accessible_go hk step (h w (.deny delayed) (.deny (negative_receive hn)))

/-- Exact compiled NotT: unlike formula-keyed lookup, the real read
decides which old value is placed at the new negative role. -/
theorem notT_head_fund {a : E} {C F : Frame} {r l : Role}
    (B : Bases R k a) (code : Code R k F)
    (h : Read F r (pos (.neg a))) (T : Code R k (⟨l,neg a⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.notT a l h T))
    (came : Pos (hk:=hk) (notBases (hk:=hk) B) (g.read h))
    (child : Neg (hk:=hk) B (.negOut (g.read h)) →
      accessible hk (.exec T (.cons (.negOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec T (.cons (.negOut (g.read h)) g))
  · rw [next,actual]; rfl
  · exact child (notT_candidate came)

theorem notF_head_fund {a : E} {C F : Frame} {r l : Role}
    (B : Bases R k a) (code : Code R k F)
    (h : Read F r (neg (.neg a))) (T : Code R k (⟨l,pos a⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.notF a l h T))
    (came : Neg (hk:=hk) (notBases (hk:=hk) B) (g.read h))
    (child : Pos (hk:=hk) B (.posOut (g.read h)) →
      accessible hk (.exec T (.cons (.posOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec T (.cons (.posOut (g.read h)) g))
  · rw [next,actual]; rfl
  · exact child (notF_candidate came)

theorem andT_head_fund {a b : E} {C F : Frame} {j l r : Role}
    (A : Bases R k a) (B : Bases R k b) (code : Code R k F)
    (h : Read F j (pos (.conj a b))) (T : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.andT a b l r h T))
    (came : Pos (hk:=hk) (andBases (hk:=hk) A B) (g.read h))
    (child : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a))
      (q : CCell R k D (pos b)), Pos (hk:=hk) A p → Pos (hk:=hk) B q →
      accessible hk (.exec T (.cons p (.cons q (w.env g))))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=samePlay (g.read h) (.split T g))
  · rw [next,actual]; rfl
  · exact andT_candidate A B T g _ came child

#print axioms negative_receive
#print axioms notT_head_fund
#print axioms notF_head_fund
#print axioms andT_head_fund
#print axioms notT_candidate
#print axioms andT_candidate
end StockLazyUnifiedFront.ScopeCredit

