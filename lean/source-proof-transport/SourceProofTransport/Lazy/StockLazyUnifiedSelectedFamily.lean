import SourceProofTransport.Lazy.StockLazyUnifiedAuthoredFamilyFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badPositive)
open StockReadyMath (Zig rootBeta)
open StockReadyAll (rigidEq)
open ScopedSem (Algebra Objects Stack eval visible pullNames push)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Logical (non-consuming) admissibility of the actual selection.
The proof does not allocate a budget or imply an activation occurred. -/
structure ActualInstances (R : Root) (k s : Nat) where
  candidate : Obj R k s → CoreTests R k
  authorized : E → Obj R k s → Prop
  exactTag : ∀ t d, authorized t d → ScopedSem.tag s d = t

def SelectedFamilyCheck {s old : Nat} (G : ActualInstances R k s)
    {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
      (d : Obj R k s), G.authorized t d →
    ∀ q : CCell R k D (neg (E.plug t 0 a)),
      CrossNeg (hk:=hk) (G.candidate d) q →
      accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

def selectionTest {s : Nat} (G : ActualInstances R k s) {C a}
    (p : PCore (Code R k) k C a) : Prop :=
  match a,p with
  | .all u _b,.family hf ha P g =>
    if same : u = s then SelectedFamilyCheck (hk:=hk) (same.symm ▸ G) hf ha P g else False
  | _,_ => False

def selectedAlls {s : Nat} (G : ActualInstances R k s) : CoreTests R k where
  admits := selectionTest (hk:=hk) G
  lift := by
    intro C a p row h
    cases p with
    | family hf ha P g =>
      change selectionTest (hk:=hk) G (.family hf ha P g) at h
      simp only [liftPCore,selectionTest] at h ⊢
      split at h
      · rename_i same
        simp only [same,↓reduceDIte]
        intro D w t ht d exact q good
        have run := h ((Future.snoc (.id _) row).thenDo w) ht d exact q good
        simpa only [Future.env_comp,Future.env] using run
      · contradiction
    | _ => exact h

theorem selected_generated_family {s old : Nat} {C F : Frame} {a : E} {r : Role}
    (G : ActualInstances R k s)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (fromSource : SelectedFamilyCheck (hk:=hk) G hf ha P g) :
    CrossPos (hk:=hk) (selectedAlls (hk:=hk) G) (.family hf ha P g) := by
  apply crossBase_positive
  apply CoreBase.core (.family hf ha P g)
  change selectionTest (hk:=hk) G (.family hf ha P g)
  simp only [selectionTest,↓reduceDIte]
  intro D w t ht d htag q hq
  exact fromSource w ht d htag q hq

theorem selected_request {s : Nat} {C : Frame} {a t : E}
    (G : ActualInstances R k s)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : G.authorized t d)
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : CrossNeg (hk:=hk) (G.candidate d) q) :
    CrossNeg (hk:=hk) (selectedAlls (hk:=hk) G) (.request t ht q) := by
  have frozen : ∀ {D : Frame} (w : Future C D),
      w.cell (R:=R) (.request (a:=a) t ht q) = .request t ht (w.cell q) := by
    intro D w
    induction w with
    | id => rfl
    | snoc w row ih =>
      change (w.cell (.request (a:=a) t ht q)).lift row = _
      rw [ih]
      rfl
  intro D w b p admitted n z
  rw [frozen w]
  cases admitted with
  | neutral h =>
    intro bad
    exact False.elim (badPositive bad _ h.mem)
  | core p admitted =>
    have same := rigidEq z p.rigid (show rootBeta (E.all s a) = none by rfl)
    subst b
    cases p with
    | family hf ha P g =>
      change selectionTest (hk:=hk) G (.family hf ha P g) at admitted
      simp only [selectionTest,↓reduceDIte] at admitted
      exact accessible_go hk (selected_family_rigid hf ha P g ht _ z)
        (admitted (.id _) ht d tagged _ (crossNeg_future hq w))

theorem selected_spec {s : Nat} {C : Frame} {a t : E}
    (G : ActualInstances R k s)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : G.authorized t d)
    (p : CCell R k C (pos (E.all s a))) (hp : CrossPos (hk:=hk) (selectedAlls (hk:=hk) G) p) :
    CrossPos (hk:=hk) (G.candidate d) (.specOut t ht p) := by
  intro D w b q good n z
  rw [Future.specOut]
  apply accessible_go hk (actual_any_project hk ht _ q z)
  exact hp w _ (selected_request G ht d tagged _ (crossNeg_receive q z good)) (.nil _)

def sourceInstances (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) (s : Nat) (a : E) (sorts : Typed k (visible ρ)) :
    ActualInstances R k s where
  candidate d := (eval M ρ (push ⟨s,d⟩ σ) a).2
  authorized t d := t.kind k [] = some (.obj s) ∧ d = concreteObject M ρ σ s t ∧ paint (visible ρ) t = t
  exactTag := by
    rintro t d ⟨ht,rfl,printed⟩
    exact (concreteObject_exact M ρ σ sorts (OK.ofCheck ht)).2.trans printed

theorem concrete_scope_natural (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) {s : Nat} {t : E} {B : StockScopeReady.Ren k}
    (sorts : Typed k (visible ρ)) (ht : OK k [] t (.obj s)) :
    concreteObject M ρ σ s (paint (StockScopeReady.lookup B) t) =
      concreteObject M (pullNames M ρ B) σ s t := by
  unfold concreteObject
  rw [ScopedSem.eval_pull sorts ht]

theorem selected_original_family {s old : Nat} {C F : Frame} {a : E} {r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf ha P g) :
    CrossPos (hk:=hk) (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
      (.family hf ha P g) := by
  apply selected_generated_family
  intro D w t ht d object q valid
  obtain ⟨_,rfl,_⟩ := object
  apply ih w ht q
  rw [named_body_same_candidate (hk:=hk) ρ σ sorts body ha ht]
  have packed := (concreteObject_exact (crossAlgebra R k hk) ρ σ sorts (OK.ofCheck ht)).1
  rw [ScopedSem.instanceAt sorts body (OK.ofCheck ht),packed]
  intro E' future b p ok n route
  exact valid future p ok route

theorem selected_projected_spec (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {s : Nat} {a t : E} (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    (p : CCell R k C (pos (E.all s a)))
    (held : CrossPos (hk:=hk)
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts)) p) :
    CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 (.specOut t ht p) := by
  let M := crossAlgebra R k hk
  let d := concreteObject M ρ σ s t
  have packed := (concreteObject_exact M ρ σ sorts (OK.ofCheck ht)).1
  rw [ScopedSem.instanceAt sorts matrix (OK.ofCheck ht),packed]
  intro D w b q valid n route
  exact selected_spec (sourceInstances M ρ σ s a sorts) ht d ⟨ht,rfl,exactView⟩ p held w q valid route

theorem selected_projected_allT (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s : Nat} {a t : E} (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    {C F : Frame} {r z : Role} (code : Code R k F) (read : Read F r (pos (E.all s a)))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (held : CrossPos (hk:=hk)
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts)) (g.read read))
    (child : CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2
        (.specOut t ht (g.read read)) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.specOut t ht (g.read read)) g))
  · rw [next,actual]
    rfl
  · exact child (selected_projected_spec ρ σ sorts matrix ht exactView _ held)

#print axioms concrete_scope_natural
#print axioms selected_original_family
#print axioms selected_projected_allT
end StockLazyUnifiedFront.ScopeCredit

