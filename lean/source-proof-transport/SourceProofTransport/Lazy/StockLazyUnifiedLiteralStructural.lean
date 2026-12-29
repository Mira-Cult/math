import SourceProofTransport.Lazy.StockLazyUnifiedRecursiveModal

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Pure immediate literal-parent relation on the immutable selected
proof. No reduction under a stored continuation is ranked here. -/
inductive LiteralChild : CutTree → CutTree → Prop where
  | notT (a : E) (p : CutTree) : LiteralChild p (.notT a p)
  | notF (a : E) (p : CutTree) : LiteralChild p (.notF a p)
  | andT (a b : E) (p : CutTree) : LiteralChild p (.andT a b p)
  | andFL (a b : E) (p q : CutTree) : LiteralChild p (.andF a b p q)
  | andFR (a b : E) (p q : CutTree) : LiteralChild q (.andF a b p q)
  | allT (s : Nat) (a t : E) (p : CutTree) : LiteralChild p (.allT s a t p)
  | fresh (s : Nat) (a : E) (n : Nat) (p : CutTree) : LiteralChild p (.fresh s a n p)
  | betaT (s : Nat) (a t : E) (p : CutTree) : LiteralChild p (.betaT s a t p)
  | betaF (s : Nat) (a t : E) (p : CutTree) : LiteralChild p (.betaF s a t p)
  | thin (C : Br) (p : CutTree) : LiteralChild p (.thin C p)
  | cutL (a : E) (p q : CutTree) : LiteralChild p (.cut a p q)
  | cutR (a : E) (p q : CutTree) : LiteralChild q (.cut a p q)

theorem LiteralChild.shorter {p q : CutTree} (h : LiteralChild p q) :
    literalHeight p < literalHeight q := by
  cases h <;> simp only [literalHeight] <;> omega

theorem literal_scoped_call {C F D J K C' : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (old : Env (Code R k) k C D) (world : OccurrenceEnv hk old)
    (child : StockReadyAll.SourceTree k J) (scope : Mount k J K)
    (current : Env (Code R k) k C' K) (inherited : OccurrenceEnv hk current)
    (edge : LiteralChild child.erase root.erase)
    (ih : StructuralIH (.literal root base old world)) :
    accessible hk (.exec (scope.install (.ready child)) current) :=
  ih (.literal child scope current inherited) (.right _ edge.shorter)

/-- Specialization of the exact taken family is itself a mount of the
same finite literal child. Frame casts cannot select substitute code. -/
def actualSpecializationMount {s old : Nat} {a t : E} {r : Role} {J F : Frame}
    (m : Mount k J (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (ht : t.kind k [] = some (.obj s)) :
    Mount k J (⟨r,neg (E.plug t 0 a)⟩::F) :=
  let b := StockScopeReady.Binding.actual old t ht
  .cast (StockLazyQuantRun.familyRepaint (F:=F) (a:=a) (r:=r) b rfl rfl hf ha) (.paint [b] m)

theorem actualSpecializationMount_install {s old : Nat} {a t : E} {r : Role} {J F : Frame}
    (m : Mount k J (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (ht : t.kind k [] = some (.obj s)) (p : Code R k J) :
    (sourceScopes R k).specialize (m.install p) hf ha ht =
      (actualSpecializationMount m hf ha ht).install p := rfl

/-- Fresh at an installed proof head uses structural IH on the exact
old body under its actual mounted request. There is no supplied
termination assertion for the captured body or a selected query trace. -/
theorem literal_mounted_fresh {s old : Nat} {C F D J : Frame} {a : E} {r z : Role}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J)
    (opened : Mount k J (⟨z,neg (E.plug (.p s old) 0 a)⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (formula : OK k [s] a .fm)
    (read : Read D r (neg (E.all s a))) (hf : bound (bracket D) ≤ old)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) =
      .rule (.fresh s a old z read hf (opened.install (Code.ready (R:=R) body))))
    (test : Included
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
      (world.read read).candidate)
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_fresh ρ σ sorts formula _ read hf _ g world actual test
  intro D' future t ht q valid
  let M := crossAlgebra R k hk
  let X := (eval M (pullNames M ρ [StockScopeReady.Binding.actual old t ht]) σ
    (E.plug (.p s old) 0 a)).2
  let nextWorld := OccurrenceEnv.cons (r:=⟨z,neg (E.plug t 0 a)⟩) ⟨X,valid⟩ (world.future future)
  rw [actualSpecializationMount_install]
  exact literal_scoped_call root base g world body (actualSpecializationMount opened hf _ ht)
    _ nextWorld edge ih

/-- AllT's one actual bound output under the old full capture receives
the very same selected semantic object and the exact recursive body. -/
theorem literal_mounted_allT {s : Nat} {a t : E} {C F D J : Frame} {r z : Role}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨z,pos (E.plug t 0 a)⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (formula : OK k [s] a .fm)
    (read : Read D r (pos (E.all s a))) (ht : t.kind k [] = some (.obj s))
    (view : paint (visible ρ) t = t)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.allT s a t z read ht (opened.install (Code.ready (R:=R) body))))
    (test : (world.read read).candidate =
      selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_allT ρ σ sorts formula ht view _ read _ g world actual test
  intro inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_thin {K : Frame} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (K))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (map : ThinMap D K)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.thin map (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply actual_thin_world _ map _ g world actual
  intro inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_notT {a : E} {r z : Role} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨z,neg a⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (X : CoreTests R k) (read : Read D r (pos (.neg a)))
    (port : Included (world.read read).candidate (crossNot (hk:=hk) X))
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.notT a z read (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_notT X _ read _ g world actual port
  intro inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_betaT {s : Nat} {a t : E} {r z : Role} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨z,pos (E.plug t 0 a)⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (read : Read D r (pos (.ap (.abs s a) t)))
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.betaT s a t z read (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_betaT _ read _ g world actual
  intro alias same inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_notF {a : E} {r z : Role} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨z,pos a⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (X : CoreTests R k) (read : Read D r (neg (.neg a)))
    (port : Included (crossNot (hk:=hk) X) (world.read read).candidate)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.notF a z read (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_notF X _ read _ g world actual port
  intro inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_betaF {s : Nat} {a t : E} {r z : Role} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨z,neg (E.plug t 0 a)⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (read : Read D r (neg (.ap (.abs s a) t)))
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.betaF s a t z read (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_betaF _ read _ g world actual
  intro alias same inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_andT {a b : E} {r l j : Role} {C F D J : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (body : StockReadyAll.SourceTree k J) (opened : Mount k J (⟨l,pos a⟩::⟨j,pos b⟩::D))
    (edge : LiteralChild body.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (X Y : CoreTests R k) (read : Read D r (pos (.conj a b)))
    (port : Included (world.read read).candidate (crossAnd (hk:=hk) X Y))
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) = .rule (.andT a b l j read (opened.install (Code.ready (R:=R) body))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_andT X Y _ read _ g world actual port
  intro D' w p q pO qO pe qe inherited
  exact literal_scoped_call root base g world body opened _ inherited edge ih

theorem literal_mounted_andF {a b : E} {r l j : Role} {C F D J K : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (L : StockReadyAll.SourceTree k J) (mL : Mount k J (⟨l,neg a⟩::D))
    (T : StockReadyAll.SourceTree k K) (mT : Mount k K (⟨j,neg b⟩::D))
    (left : LiteralChild L.erase root.erase) (right : LiteralChild T.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (X Y : CoreTests R k) (read : Read D r (neg (.conj a b)))
    (port : Included (crossAnd (hk:=hk) X Y) (world.read read).candidate)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) =
      .rule (.andF a b l j read (mL.install (Code.ready (R:=R) L)) (mT.install (Code.ready (R:=R) T))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  apply world_andF X Y _ read _ _ g world actual port
  · intro D w q qO qe inherited
    exact literal_scoped_call root base g world L mL _ inherited left ih
  · intro D w q qO qe inherited
    exact literal_scoped_call root base g world T mT _ inherited right ih

theorem literal_mounted_cut {a : E} {l j : Role} {C F D J K : Frame}
    (root : StockReadyAll.SourceTree k F) (base : Mount k F D)
    (L : StockReadyAll.SourceTree k J) (mL : Mount k J (⟨l,neg a⟩::D))
    (T : StockReadyAll.SourceTree k K) (mT : Mount k K (⟨j,pos a⟩::D))
    (left : LiteralChild L.erase root.erase) (right : LiteralChild T.erase root.erase)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (wf : a.kind k [] = some .fm)
    (actual : revealHead hk (base.install (Code.ready (R:=R) root)) =
      .rule (.cut a l j wf (mL.install (Code.ready (R:=R) L)) (mT.install (Code.ready (R:=R) T))))
    (ih : StructuralIH (.literal root base g world)) :
    accessible hk (.exec (base.install (Code.ready (R:=R) root)) g) := by
  let X := (compilePivot (hk:=hk) ρ σ sorts a).consumer
  apply cross_cut_fund X _ wf _ _ g actual
  · intro D w q good
    let qO : Occurrence q hk := ⟨X,good⟩
    exact literal_scoped_call root base g world L mL _ (.cons qO (world.future w)) left ih
  · intro good
    let pO : Occurrence (.clos (mL.install (Code.ready (R:=R) L)) g) hk := ⟨X,good⟩
    exact literal_scoped_call root base g world T mT _ (.cons pO world) right ih

#print axioms literal_mounted_thin
#print axioms literal_mounted_notT
#print axioms literal_mounted_notF
#print axioms literal_mounted_andT
#print axioms literal_mounted_andF
#print axioms literal_mounted_betaT
#print axioms literal_mounted_betaF
#print axioms literal_mounted_cut

#print axioms literal_scoped_call
#print axioms actualSpecializationMount_install
#print axioms literal_mounted_fresh
#print axioms literal_mounted_allT
end StockLazyUnifiedFront.ScopeCredit

