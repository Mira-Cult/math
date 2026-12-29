import SourceProofTransport.Lazy.StockLazyUnifiedMountedComp

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badPositive value lineValue)
open StockReadyAll (rigidEq lineLift)
open StockReadyMath (rootBeta)

variable {R : Root} {k : Nat} {hk : 1 < k}

def Future.kont {C D : Frame} {x y : E} (w : Future C D)
    (J : Kont (Code R k) k C x y) : Kont (Code R k) k D x y :=
  match w with
  | .id _ => J
  | .snoc t a => (t.kont J).lift a

def Future.line {C D : Frame} {x y : E} (w : Future C D) (p : ILine k C x y) : ILine k D x y :=
  match w with
  | .id _ => p
  | .snoc t a => lineLift (t.line p) a

theorem Future.kont_comp {C D B : Frame} {x y : E} (w : Future C D) (u : Future D B)
    (j : Kont (Code R k) k C x y) :
    (w.thenDo u).kont j = u.kont (w.kont j) := by
  induction u with
  | id => rfl
  | snoc u h ih =>
    change ((w.thenDo u).kont j).lift h = (u.kont (w.kont j)).lift h
    rw [ih]

theorem Future.takeLine {C D : Frame} {x y : E} (w : Future C D)
    (j : Kont (Code R k) k C x y) : w.cell (.takeLine j) = .takeLine (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.takeLine j)).lift row = _
    rw [ih]
    rfl

theorem Future.use {C D : Frame} {x y : E} (w : Future C D) (q : CCell R k C (neg (.eq x y))) :
    w.kont (.use q) = .use (w.cell q) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,ih,Kont.lift,Future.cell]

theorem Future.refute {C D : Frame} (w : Future C D) (x : E) :
    w.kont (.refute (Code:=Code R k) x) = .refute x := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,ih,Kont.lift]

/-- The arithmetic return's local continuation judgment is
orthogonal to real typed proof lines and stable future mounts. -/
def RetFund {C : Frame} {x y : E} (J : Kont (Code R k) k C x y) : Prop :=
  ∀ {D : Frame} (w : Future C D) (d : ILine k D x y), accessible hk (.retLine d (w.kont J))

theorem ret_future {C D : Frame} {x y : E} (J : Kont (Code R k) k C x y)
    (w : Future C D) (valid : RetFund (hk:=hk) J) :
    RetFund (hk:=hk) (w.kont J) := by
  intro F v d
  rw [← Future.kont_comp]
  exact valid (w.thenDo v) d

theorem takeLine_candidate {C : Frame} {x y : E} (J : Kont (Code R k) k C x y)
    (valid : RetFund (hk:=hk) J) : CrossNeg (hk:=hk) (eqCores R k) (.takeLine J) := by
  intro D w b p good n z
  rw [Future.takeLine]
  cases good with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | core core good =>
    have same := rigidEq z core.rigid (show rootBeta (.eq x y) = none by rfl)
    subst b
    cases core with
    | line d =>
      exact accessible_go hk (y:=.retLine d (w.kont J)) rfl (valid w d)

theorem ret_use_fund {C : Frame} {x y : E} (q : CCell R k C (neg (.eq x y)))
    (valid : CrossNeg (hk:=hk) (eqCores R k) q) :
    RetFund (hk:=hk) (.use q) := by
  intro D w d
  rw [Future.use]
  apply accessible_go hk (y:=samePlay (.line d) (w.cell q)) rfl
  exact valid w _ (.core (.line d) True.intro) (.nil _)

theorem ret_refute_fund {C : Frame} (x : E) :
    RetFund (hk:=hk) (.refute (Code:=Code R k) (C:=C) x) := by
  intro D w d
  intro old
  have same := lineValue (badPositive old) d.erase d.erase_check
  rw [d.erase_ends] at same
  change value x + 1 = 0 at same
  omega

/-- Exact positive hypothesis on the actual captured Env, not on
an arbitrary same-print equality slot. -/
def EqWorld {C F : Frame} (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {x y : E} {r : Role} (h : Read F r (pos (.eq x y))),
    CrossPos (hk:=hk) (eqCores R k) ((w.env g).read h)

theorem eqWorld_future {C D F : Frame} (g : Env (Code R k) k C F) (w : Future C D)
    (valid : EqWorld (hk:=hk) g) : EqWorld (hk:=hk) (w.env g) := by
  intro E v x y r h B t b q ok n z
  rw [← Future.env_comp]
  exact valid (w.thenDo v) h t q ok z

theorem arith_hyp_fund {C F : Frame} {x y : E} {r : Role}
    (h : Read F r (pos (.eq x y))) (g : Env (Code R k) k C F) (J : Kont (Code R k) k C x y)
    (world : EqWorld (hk:=hk) g) (kont : RetFund (hk:=hk) J) :
    accessible hk (.arith (.hyp x y h) g J) :=
  accessible_go hk rfl (world (.id _) h (.id _) _ (takeLine_candidate J kont) (.nil _))

theorem Future.kont_sym {C D : Frame} {x y : E} (w : Future C D) (j : Kont (Code R k) k C y x) :
    w.kont (.sym j) = .sym (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,ih,Kont.lift]

theorem ret_sym_fund {C : Frame} {x y : E} (j : Kont (Code R k) k C y x) (v : RetFund (hk:=hk) j) :
    RetFund (hk:=hk) (.sym j) := by
  intro D w d
  rw [Future.kont_sym]
  exact accessible_go hk (y:=.retLine (.sym d) (w.kont j)) rfl (v w (.sym d))

theorem Future.kont_succ {C D : Frame} {x y : E} (w : Future C D) (j : Kont (Code R k) k C (.succ x) (.succ y)) :
    w.kont (.succ j) = .succ (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,ih,Kont.lift]

theorem ret_succ_fund {C : Frame} {x y : E} (j : Kont (Code R k) k C (.succ x) (.succ y)) (v : RetFund (hk:=hk) j) :
    RetFund (hk:=hk) (.succ j) := by
  intro D w d
  rw [Future.kont_succ]
  exact accessible_go hk (y:=.retLine (.succ d) (w.kont j)) rfl (v w (.succ d))

theorem Future.kont_inj {C D : Frame} {x y : E} (w : Future C D) (j : Kont (Code R k) k C x y) :
    w.kont (.inj j) = .inj (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,ih,Kont.lift]

theorem ret_inj_fund {C : Frame} {x y : E} (j : Kont (Code R k) k C x y) (v : RetFund (hk:=hk) j) :
    RetFund (hk:=hk) (.inj j) := by
  intro D w d
  rw [Future.kont_inj]
  exact accessible_go hk (y:=.retLine (.inj _ _ d) (w.kont j)) rfl (v w (.inj _ _ d))

theorem Future.kont_transL {C D F : Frame} {x y z : E} (w : Future C D)
    (p : ILine k F y z) (g : Env (Code R k) k C F) (j : Kont (Code R k) k C x z) :
    w.kont (.transL p g j) = .transL p (w.env g) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.env,ih,Kont.lift]

theorem Future.kont_transR {C D : Frame} {x y z : E} (w : Future C D)
    (p : ILine k C x y) (j : Kont (Code R k) k C x z) :
    w.kont (.transR p j) = .transR (w.line p) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.line,ih,Kont.lift]

theorem ret_transL_fund {C F : Frame} {x y z : E} (p : ILine k F y z)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C x z)
    (world : EqWorld (hk:=hk) g) (vJ : RetFund (hk:=hk) j)
    (right : ∀ {D : Frame} (h : Env (Code R k) k D F) (u : Kont (Code R k) k D y z),
      EqWorld (hk:=hk) h → RetFund (hk:=hk) u → accessible hk (.arith p h u)) :
    RetFund (hk:=hk) (.transL p g j) := by
  intro D w d
  rw [Future.kont_transL]
  apply accessible_go hk (y:=.arith p (w.env g) (.transR d (w.kont j))) rfl
  apply right _ _ (eqWorld_future g w world)
  intro B v e
  rw [Future.kont_transR]
  exact accessible_go hk (y:=.retLine (ILine.trans (v.line d) e) (v.kont (w.kont j))) rfl
    ((ret_future j w vJ) v (ILine.trans (v.line d) e))

theorem Future.kont_addL {C D F : Frame} {x y a b : E} (w : Future C D)
    (p : ILine k F a b) (g : Env (Code R k) k C F) (j : Kont (Code R k) k C (.add x a) (.add y b)) :
    w.kont (.addL p g j) = .addL p (w.env g) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.env,ih,Kont.lift]

theorem Future.kont_addR {C D : Frame} {x y a b : E} (w : Future C D)
    (p : ILine k C x y) (j : Kont (Code R k) k C (.add x a) (.add y b)) :
    w.kont (.addR p j) = .addR (w.line p) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.line,ih,Kont.lift]

theorem ret_addL_fund {C F : Frame} {x y a b : E} (p : ILine k F a b)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C (.add x a) (.add y b))
    (world : EqWorld (hk:=hk) g) (vJ : RetFund (hk:=hk) j)
    (right : ∀ {D : Frame} (h : Env (Code R k) k D F) (u : Kont (Code R k) k D a b),
      EqWorld (hk:=hk) h → RetFund (hk:=hk) u → accessible hk (.arith p h u)) :
    RetFund (hk:=hk) (.addL p g j) := by
  intro D w d
  rw [Future.kont_addL]
  apply accessible_go hk (y:=.arith p (w.env g) (.addR d (w.kont j))) rfl
  apply right _ _ (eqWorld_future g w world)
  intro B v e
  rw [Future.kont_addR]
  exact accessible_go hk (y:=.retLine (ILine.add (v.line d) e) (v.kont (w.kont j))) rfl
    ((ret_future j w vJ) v (ILine.add (v.line d) e))

theorem Future.kont_mulL {C D F : Frame} {x y a b : E} (w : Future C D)
    (p : ILine k F a b) (g : Env (Code R k) k C F) (j : Kont (Code R k) k C (.mul x a) (.mul y b)) :
    w.kont (.mulL p g j) = .mulL p (w.env g) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.env,ih,Kont.lift]

theorem Future.kont_mulR {C D : Frame} {x y a b : E} (w : Future C D)
    (p : ILine k C x y) (j : Kont (Code R k) k C (.mul x a) (.mul y b)) :
    w.kont (.mulR p j) = .mulR (w.line p) (w.kont j) := by
  induction w with
  | id => rfl
  | snoc w row ih => simp only [Future.kont,Future.line,ih,Kont.lift]

theorem ret_mulL_fund {C F : Frame} {x y a b : E} (p : ILine k F a b)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C (.mul x a) (.mul y b))
    (world : EqWorld (hk:=hk) g) (vJ : RetFund (hk:=hk) j)
    (right : ∀ {D : Frame} (h : Env (Code R k) k D F) (u : Kont (Code R k) k D a b),
      EqWorld (hk:=hk) h → RetFund (hk:=hk) u → accessible hk (.arith p h u)) :
    RetFund (hk:=hk) (.mulL p g j) := by
  intro D w d
  rw [Future.kont_mulL]
  apply accessible_go hk (y:=.arith p (w.env g) (.mulR d (w.kont j))) rfl
  apply right _ _ (eqWorld_future g w world)
  intro B v e
  rw [Future.kont_mulR]
  exact accessible_go hk (y:=.retLine (ILine.mul (v.line d) e) (v.kont (w.kont j))) rfl
    ((ret_future j w vJ) v (ILine.mul (v.line d) e))

/-- Every finite literal arithmetic subtree is handled by structural
induction on its actual Line. Intermediate Eq proof terms are parsed
by ordered Read or constructed by the current typed rule; no branch
performs an arbitrary arithmetic callback. -/
theorem literal_arith_fund {F : Frame} {x y : E} (line : ILine k F x y) :
    ∀ {C : Frame} (g : Env (Code R k) k C F) (J : Kont (Code R k) k C x y),
      EqWorld (hk:=hk) g → RetFund (hk:=hk) J → accessible hk (.arith line g J) := by
  induction line with
  | hyp x y h =>
    intro C g J world v
    exact arith_hyp_fund h g J world v
  | refl x h =>
    intro C g J _ v
    exact accessible_go hk (y:=.retLine (.refl x h) J) rfl (v (.id _) (.refl x h))
  | sym p ih =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.sym J)) rfl (ih g _ world (ret_sym_fund J v))
  | succ p ih =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.succ J)) rfl (ih g _ world (ret_succ_fund J v))
  | inj x y p ih =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.inj J)) rfl (ih g _ world (ret_inj_fund J v))
  | trans p q first second =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.transL q g J)) rfl (first g _ world (ret_transL_fund q g J world v second))
  | add p q first second =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.addL q g J)) rfl (first g _ world (ret_addL_fund q g J world v second))
  | mul p q first second =>
    intro C g J world v
    exact accessible_go hk (y:=.arith p g (.mulL q g J)) rfl (first g _ world (ret_mulL_fund q g J world v second))
  | addZ x h =>
    intro C g J _ v
    exact accessible_go hk (y:=.retLine (.addZ x h) J) rfl (v (.id _) (.addZ x h))
  | addS x y h j =>
    intro C g J _ v
    exact accessible_go hk (y:=.retLine (.addS x y h j) J) rfl (v (.id _) (.addS x y h j))
  | mulZ x h =>
    intro C g J _ v
    exact accessible_go hk (y:=.retLine (.mulZ x h) J) rfl (v (.id _) (.mulZ x h))
  | mulS x y h j =>
    intro C g J _ v
    exact accessible_go hk (y:=.retLine (.mulS x y h j) J) rfl (v (.id _) (.mulS x y h j))

theorem literal_impossible_fund {C F : Frame} {x : E} (P : Code R k F)
    (line : ILine k F (.succ x) .zero) (g : Env (Code R k) k C F)
    (actual : revealHead hk P = .rule (.impossible x line)) (world : EqWorld (hk:=hk) g) :
    accessible hk (.exec P g) := by
  apply accessible_go hk (y:=.arith line g (.refute x))
  · rw [next,actual]; rfl
  · exact literal_arith_fund line g _ world (ret_refute_fund x)

theorem literal_clashE_fund {C F : Frame} {x y : E} {r : Role} (P : Code R k F)
    (line : ILine k F x y) (read : Read F r (neg (.eq x y))) (g : Env (Code R k) k C F)
    (actual : revealHead hk P = .rule (.clashE line read)) (world : EqWorld (hk:=hk) g)
    (demand : CrossNeg (hk:=hk) (eqCores R k) (g.read read)) :
    accessible hk (.exec P g) := by
  apply accessible_go hk (y:=.arith line g (.use (g.read read)))
  · rw [next,actual]; rfl
  · exact literal_arith_fund line g _ world (ret_use_fund _ demand)

theorem Env.read_lift_same {C F : Frame} {r : Role} {m : Signed}
    (g : Env (Code R k) k C F) (h : Read F r m) (row : Row) :
    (g.lift row).read h = (g.read h).lift row := by
  cases g with
  | nil =>
    have empty := h.hit
    simp at empty
  | @cons F r' p g =>
    rcases h with ⟨i,hit⟩
    cases i with
    | zero =>
      have same := Option.some.inj hit
      cases same
      rfl
    | succ i => exact read_lift_same g ⟨i,hit⟩ row
termination_by structural g

theorem Future.read_same {C D F : Frame} {r : Role} {m : Signed}
    (w : Future C D) (g : Env (Code R k) k C F) (h : Read F r m) :
    (w.env g).read h = w.cell (g.read h) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change ((w.env g).lift row).read h = (w.cell (g.read h)).lift row
    rw [Env.read_lift_same,ih]

theorem world_eq_exact {C F : Frame} {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g)
    (authored : ∀ {x y : E} {r : Role} (h : Read F r (pos (.eq x y))),
      Included (world.read h).candidate (eqCores R k)) :
    EqWorld (hk:=hk) g := by
  intro D w x y r h
  rw [Future.read_same]
  have current : CrossPos (hk:=hk) (eqCores R k) (g.read h) :=
    cross_pos_monotone (authored h) (world.read h).realizes
  intro B v b q take n z
  exact crossPos_future current w v q take z

theorem bot_stop_fund {C : Frame} : CrossNeg (hk:=hk) (rejectCores R k) (.stop (C:=C)) := by
  intro D w b p admitted n z old
  cases admitted with
  | neutral read => exact False.elim (badPositive old _ read.mem)
  | core p h => exact False.elim h

theorem literal_bot_fund {C F : Frame} {r : Role} (P : Code R k F)
    (h : Read F r (pos .bot)) (g : Env (Code R k) k C F)
    (actual : revealHead hk P = .rule (.bot h)) (valid : CrossPos (hk:=hk) (rejectCores R k) (g.read h)) :
    accessible hk (.exec P g) := by
  apply accessible_go hk (y:=samePlay (g.read h) .stop)
  · rw [next,actual]; rfl
  · exact valid (.id _) .stop bot_stop_fund (.nil _)

theorem literal_id_fund {C F : Frame} {r l : Role} {x y : E} (P : Code R k F)
    (p : Read F r (pos (.ap x y))) (q : Read F l (neg (.ap x y)))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk P = .rule (.ident x y p q))
    (ports : Included (world.read p).candidate (world.read q).candidate) :
    accessible hk (.exec P g) := by
  apply accessible_go hk (y:=samePlay (g.read p) (g.read q))
  · rw [next,actual]; rfl
  · exact oriented_play (world.read p) (world.read q) ports (.nil _)

#print axioms world_eq_exact
#print axioms literal_bot_fund
#print axioms literal_id_fund
#print axioms literal_arith_fund
#print axioms literal_impossible_fund
#print axioms literal_clashE_fund

#print axioms ret_use_fund
#print axioms ret_refute_fund
#print axioms arith_hyp_fund
end StockLazyUnifiedFront.ScopeCredit

