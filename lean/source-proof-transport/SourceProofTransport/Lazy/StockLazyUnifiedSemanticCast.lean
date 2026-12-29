import SourceProofTransport.Lazy.StockLazyUnifiedCoreAlgebra

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig)
open ScopedSem (Algebra Objects Stack eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

def concreteObject (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) (s : Nat) (t : E) : Obj R k s :=
  ScopedSem.proj M s (eval M ρ σ t).1

theorem concreteObject_exact (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) {s : Nat} {t : E}
    (old : Typed k (visible ρ)) (ht : OK k [] t (.obj s)) :
    (eval M ρ σ t).1 = ⟨s,concreteObject M ρ σ s t⟩ ∧
      ScopedSem.tag s (concreteObject M ρ σ s t) = paint (visible ρ) t := by
  obtain ⟨d,whole,tag⟩ := ScopedSem.exact_value (M:=M) (σ:=σ) old ht
  have proj : concreteObject M ρ σ s t = d := by
    unfold concreteObject
    rw [whole,ScopedSem.proj_pack]
  rw [proj]
  exact ⟨whole,tag.symm⟩

theorem concrete_free_visible (M : Algebra (CoreTests R k)) :
    visible (ScopedSem.free M) = E.p := by
  funext s i
  cases s <;> rfl

theorem concrete_free_tag (M : Algebra (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s : Nat} {t : E} (ht : OK k [] t (.obj s)) :
    ScopedSem.tag s (concreteObject M (ScopedSem.free M) σ s t) = t := by
  have sorts : Typed k (visible (ScopedSem.free M)) := by
    rw [concrete_free_visible]
    intro s i hi
    exact .p hi
  rw [(concreteObject_exact M (ScopedSem.free M) σ sorts ht).2,concrete_free_visible,paint_id]

/-- The semantic argument is the evaluated object from the selected
syntax, not an arbitrary functional object with the same displayed
tag.  A painted environment requires the actual matching tag at the
dynamic boundary (free nominal environments provide it automatically). -/
theorem actual_projected_semantic_spec (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {s : Nat} {a t : E}
    (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    (p : CCell R k C (pos (E.all s a)))
    (hp : Pos (hk:=hk) (((eval (orderedAlgebra R k hk) ρ σ (E.all s a)).2).at (E.all s a)) p) :
    Pos (hk:=hk) (((eval (orderedAlgebra R k hk) ρ σ (E.plug t 0 a)).2).at (E.plug t 0 a))
      (.specOut t ht p) := by
  let M := orderedAlgebra R k hk
  let d := concreteObject M ρ σ s t
  have ht' : OK k [] t (.obj s) := OK.ofCheck ht
  have e : (eval M ρ σ t).1 = ⟨s,d⟩ ∧ ScopedSem.tag s d = paint (visible ρ) t :=
    concreteObject_exact M ρ σ sorts ht'
  rw [ScopedSem.instanceAt sorts matrix ht',e.1]
  intro D w q hq
  exact actual_object_spec (fun d => (eval M ρ (ScopedSem.push ⟨s,d⟩ σ) a).2)
    ht d (e.2.trans exactView) p hp w q hq

theorem actual_projected_semantic_allT (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s : Nat} {a t : E} (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    {C F : Frame} {r z : Role} (code : Code R k F) (read : Read F r (pos (E.all s a)))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (held : Pos (hk:=hk) (((eval (orderedAlgebra R k hk) ρ σ (E.all s a)).2).at (E.all s a)) (g.read read))
    (child : Pos (hk:=hk) (((eval (orderedAlgebra R k hk) ρ σ (E.plug t 0 a)).2).at _)
        (.specOut t ht (g.read read)) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.specOut t ht (g.read read)) g))
  · rw [next,actual]
    rfl
  · exact child (actual_projected_semantic_spec ρ σ sorts matrix ht exactView _ held)

def CrossNeg (X : CoreTests R k) {C : Frame} {a : E} (q : CCell R k C (neg a)) : Prop :=
  ∀ {D : Frame} (w : Future C D) {b : E} (p : CCell R k D (pos b)),
    CoreBase X b p → ∀ {n : Nat} (route : Zig rootBeta b a n),
      accessible hk (.play p (w.cell q) route)

def CrossPos (X : CoreTests R k) {C : Frame} {a : E} (p : CCell R k C (pos a)) : Prop :=
  ∀ {D : Frame} (w : Future C D) {b : E} (q : CCell R k D (neg b)),
    CrossNeg (hk:=hk) X q → ∀ {n : Nat} (route : Zig rootBeta a b n),
      accessible hk (.play (w.cell p) q route)

theorem Future.castP_any {C D : Frame} {a b : E} {n : Nat} (w : Future C D)
    (p : CCell R k C (pos a)) (z : Zig rootBeta a b n) :
    w.cell (.castP z p) = .castP z (w.cell p) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.castP z p)).lift row = _
    rw [ih]
    rfl

theorem Future.castN_any {C D : Frame} {a b : E} {n : Nat} (w : Future C D)
    (q : CCell R k C (neg a)) (z : Zig rootBeta a b n) :
    w.cell (.castN z q) = .castN z (w.cell q) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.castN z q)).lift row = _
    rw [ih]
    rfl

theorem crossBase_positive {C : Frame} {a : E} {p : CCell R k C (pos a)} {X : CoreTests R k}
    (h : CoreBase X a p) : CrossPos (hk:=hk) X p := by
  intro D w b q good n z
  exact good (.id _) (w.cell p) ((X.at a).future w h) z

theorem crossPos_future {a : E} {C D : Frame} {X : CoreTests R k} {p : CCell R k C (pos a)}
    (h : CrossPos (hk:=hk) X p) (w : Future C D) : CrossPos (hk:=hk) X (w.cell p) := by
  intro F v b q good n z
  rw [← Future.cell_comp]
  exact h (w.thenDo v) q good z

theorem crossNeg_future {a : E} {C D : Frame} {X : CoreTests R k} {q : CCell R k C (neg a)}
    (h : CrossNeg (hk:=hk) X q) (w : Future C D) : CrossNeg (hk:=hk) X (w.cell q) := by
  intro F v b p good n z
  rw [← Future.cell_comp]
  exact h (w.thenDo v) p good z

theorem crossPos_cast {a b : E} {C : Frame} {X : CoreTests R k} {n : Nat}
    {p : CCell R k C (pos a)} (z : Zig rootBeta a b n)
    (h : CrossPos (hk:=hk) X p) : CrossPos (hk:=hk) X (.castP z p) := by
  intro D w c q good m y
  rw [Future.castP_any]
  exact accessible_same_next (cast_positive_exact hk _ _ _ _) (h w q good (appendZig z y))

theorem crossNeg_cast {a b : E} {C : Frame} {X : CoreTests R k} {n : Nat}
    {q : CCell R k C (neg a)} (z : Zig rootBeta a b n)
    (h : CrossNeg (hk:=hk) X q) : CrossNeg (hk:=hk) X (.castN z q) := by
  intro D w c p good m y
  rw [Future.castN_any]
  exact accessible_same_next (cast_negative_exact hk _ _ _ _) (h w p good (appendZig y (reverseZig z)))

theorem semantic_beta_cross_pos (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) {C : Frame} {s : Nat} {a t : E}
    (sorts : Typed k (visible ρ)) (good : OK k [] (.ap (.abs s a) t) .fm)
    (p : CCell R k C (pos (.ap (.abs s a) t)))
    (supplied : CrossPos (hk:=hk) (eval M ρ σ (.ap (.abs s a) t)).2 p) :
    CrossPos (hk:=hk) (eval M ρ σ (E.plug t 0 a)).2
      (.castP (.forth (show rootBeta (.ap (.abs s a) t) = some (E.plug t 0 a) by rfl)
        (.nil _)) p) := by
  rw [← (ScopedSem.beta (M:=M) (σ:=σ) sorts good).2]
  exact crossPos_cast _ supplied

#print axioms actual_projected_semantic_allT
#print axioms concrete_free_tag
#print axioms crossNeg_cast
#print axioms semantic_beta_cross_pos
end StockLazyUnifiedFront.ScopeCredit

