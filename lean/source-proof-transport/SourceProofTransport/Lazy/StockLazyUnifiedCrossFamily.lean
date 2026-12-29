import SourceProofTransport.Lazy.StockLazyUnifiedSemanticCast

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badPositive)
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig rigidEq)

variable {R : Root} {k : Nat} {hk : 1 < k}

def reattachAt {a b : E} {C : Frame} {n : Nat}
    (v : View (NHead (Code R k) k C) b) (z : Zig rootBeta a b n) :
    View (NHead (Code R k) k C) a :=
  ⟨v.base,_,appendZig v.path (reverseZig z),v.head⟩

theorem received_any {a b : E} {C : Frame} {n : Nat} (q : CCell R k C (neg b))
    (z : Zig rootBeta a b n) : receivedNeg q z = reattach (reattachAt (signedView q) z) := by
  let v := signedView q
  let path : W v.base b := W.pack v.path
  have eq : (((W.id a).cat (W.pack z)).cat path.rev).rev = path.cat (W.pack z).rev := by
    rw [W.id_cat,W.rev_cat,W.rev_rev]
  exact congrArg (fun (w : W v.base a) => Cell.castN w.2 v.head.value) eq

theorem received_lift_any {a b : E} {C : Frame} {n : Nat} (q : CCell R k C (neg b))
    (z : Zig rootBeta a b n) (row : Row) :
    (receivedNeg q z).lift row = receivedNeg (q.lift row) z := by
  rw [received_any,received_any,nView_lift]
  change Cell.castN _ ((signedView q).head.value.lift row) =
    Cell.castN _ ((liftNHead (signedView q).head row).value)
  rw [nHeadValue_lift]
  rfl

theorem Future.receive_any {a b : E} {C D : Frame} {n : Nat} (w : Future C D)
    (q : CCell R k C (neg b)) (z : Zig rootBeta a b n) :
    w.cell (receivedNeg q z) = receivedNeg (w.cell q) z := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (receivedNeg q z)).lift row = _
    rw [ih,received_lift_any]
    rfl

theorem received_any_next {a b c : E} {C : Frame} {n m : Nat}
    (p : CCell R k C (pos c)) (q : CCell R k C (neg b))
    (z : Zig rootBeta a b n) (y : Zig rootBeta c a m) :
    next hk (.play p (receivedNeg q z) y) = next hk (.play p q (appendZig y z)) := by
  rw [received_any]
  let l := signedView p
  let v := signedView q
  let f := fun (u : View (NHead (Code R k) k C) a) =>
      Result.act (R:=R) (heads (sourceScopes R k) l.head u.head
        (appendZig (appendZig l.path y) (reverseZig u.path)))
  change f (signedView (reattach (reattachAt v z))) = _
  rw [view_reattach]
  let finish := fun (w : W l.base v.base) => Result.act (R:=R) (heads (sourceScopes R k) l.head v.head w.2)
  change finish (((W.pack l.path).cat (W.pack y)).cat (((W.pack v.path).cat (W.pack z).rev).rev)) =
    finish (((W.pack l.path).cat ((W.pack y).cat (W.pack z))).cat (W.pack v.path).rev)
  apply congrArg finish
  rw [W.rev_cat,W.rev_rev,← W.cat_assoc,← W.cat_assoc]

theorem crossNeg_receive {a b : E} {C : Frame} {X : CoreTests R k} {n : Nat}
    (q : CCell R k C (neg b)) (z : Zig rootBeta a b n)
    (h : CrossNeg (hk:=hk) X q) : CrossNeg (hk:=hk) X (receivedNeg q z) := by
  intro D w c p good m y
  rw [Future.receive_any]
  exact accessible_same_next (received_any_next p (w.cell q) z y) (h w p good (appendZig y z))

def CrossFamilyCheck {s old : Nat} (G : Obj R k s → CoreTests R k)
    {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
      (d : Obj R k s), ScopedSem.tag s d = t →
    ∀ q : CCell R k D (neg (E.plug t 0 a)),
      CrossNeg (hk:=hk) (G d) q →
      accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

def crossAllTest {s : Nat} (G : Obj R k s → CoreTests R k) {C a}
    (p : PCore (Code R k) k C a) : Prop :=
  match a,p with
  | .all u _b,.family hf ha P g =>
    if same : u = s then CrossFamilyCheck (hk:=hk) (same.symm ▸ G) hf ha P g else False
  | _,_ => False

def crossAlls {s : Nat} (G : Obj R k s → CoreTests R k) : CoreTests R k where
  admits := crossAllTest (hk:=hk) G
  lift := by
    intro C a p row h
    cases p with
    | family hf ha P g =>
      change crossAllTest (hk:=hk) G (.family hf ha P g) at h
      simp only [liftPCore,crossAllTest] at h ⊢
      split at h
      · rename_i same
        simp only [same,↓reduceDIte]
        intro D w t ht d exact q good
        have run := h ((Future.snoc (.id _) row).thenDo w) ht d exact q good
        simpa only [Future.env_comp,Future.env] using run
      · contradiction
    | _ => exact h

theorem cross_generated_family {s old : Nat} {C F : Frame} {a : E} {r : Role}
    (G : Obj R k s → CoreTests R k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (fromSource : CrossFamilyCheck (hk:=hk) G hf ha P g) :
    CrossPos (hk:=hk) (crossAlls (hk:=hk) G) (.family hf ha P g) := by
  apply crossBase_positive
  apply CoreBase.core (.family hf ha P g)
  change crossAllTest (hk:=hk) G (.family hf ha P g)
  simp only [crossAllTest,↓reduceDIte]
  intro D w t ht d htag q hq
  exact fromSource w ht d htag q hq

theorem selected_family_rigid {s old : Nat} {a t : E} {r : Role} {C F : Frame}
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ht : t.kind k [] = some (.obj s)) (q : CCell R k C (neg (E.plug t 0 a)))
    {n : Nat} (z : Zig rootBeta (E.all s a) (E.all s a) n) :
    next hk (.play (.family hf ha P g) (.request t ht q) z) =
      .act (.go (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q g))) := rfl

theorem cross_actual_object_request {s : Nat} {C : Frame} {a t : E}
    (G : Obj R k s → CoreTests R k)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : ScopedSem.tag s d = t)
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : CrossNeg (hk:=hk) (G d) q) :
    CrossNeg (hk:=hk) (crossAlls (hk:=hk) G) (.request t ht q) := by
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
      change crossAllTest (hk:=hk) G (.family hf ha P g) at admitted
      simp only [crossAllTest,↓reduceDIte] at admitted
      exact accessible_go hk (selected_family_rigid hf ha P g ht _ z)
        (admitted (.id _) ht d tagged _ (crossNeg_future hq w))

theorem cross_actual_object_spec {s : Nat} {C : Frame} {a t : E}
    (G : Obj R k s → CoreTests R k)
    (ht : t.kind k [] = some (.obj s)) (d : Obj R k s) (tagged : ScopedSem.tag s d = t)
    (p : CCell R k C (pos (E.all s a))) (hp : CrossPos (hk:=hk) (crossAlls (hk:=hk) G) p) :
    CrossPos (hk:=hk) (G d) (.specOut t ht p) := by
  intro D w b q good n z
  rw [Future.specOut]
  apply accessible_go hk (actual_any_project hk ht _ q z)
  exact hp w _ (cross_actual_object_request G ht d tagged _ (crossNeg_receive q z good)) (.nil _)

def crossAlgebra (R : Root) (k : Nat) (hk : 1 < k) : ScopedSem.Algebra (CoreTests R k) :=
  { orderedAlgebra R k hk with all := fun _ G => crossAlls (hk:=hk) G }

theorem cross_projected_spec (ρ : ScopedSem.Objects (CoreTests R k)) (σ : ScopedSem.Stack (CoreTests R k))
    {C : Frame} {s : Nat} {a t : E}
    (sorts : Typed k (ScopedSem.visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (ScopedSem.visible ρ) t = t)
    (p : CCell R k C (pos (E.all s a)))
    (hp : CrossPos (hk:=hk) (ScopedSem.eval (crossAlgebra R k hk) ρ σ (E.all s a)).2 p) :
    CrossPos (hk:=hk) (ScopedSem.eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2
      (.specOut t ht p) := by
  let M := crossAlgebra R k hk
  let d := concreteObject M ρ σ s t
  have ht' : OK k [] t (.obj s) := OK.ofCheck ht
  have e : (ScopedSem.eval M ρ σ t).1 = ⟨s,d⟩ ∧ ScopedSem.tag s d = paint (ScopedSem.visible ρ) t :=
    concreteObject_exact M ρ σ sorts ht'
  rw [ScopedSem.instanceAt sorts matrix ht',e.1]
  intro D w b q hq n z
  exact cross_actual_object_spec (fun d => (ScopedSem.eval M ρ (ScopedSem.push ⟨s,d⟩ σ) a).2)
    ht d (e.2.trans exactView) p hp w q hq z

theorem cross_projected_allT (ρ : ScopedSem.Objects (CoreTests R k)) (σ : ScopedSem.Stack (CoreTests R k))
    {s : Nat} {a t : E} (sorts : Typed k (ScopedSem.visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (ScopedSem.visible ρ) t = t)
    {C F : Frame} {r z : Role} (code : Code R k F) (read : Read F r (pos (E.all s a)))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (held : CrossPos (hk:=hk) (ScopedSem.eval (crossAlgebra R k hk) ρ σ (E.all s a)).2 (g.read read))
    (child : CrossPos (hk:=hk) (ScopedSem.eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2
        (.specOut t ht (g.read read)) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.specOut t ht (g.read read)) g))
  · rw [next,actual]
    rfl
  · exact child (cross_projected_spec ρ σ sorts matrix ht exactView _ held)

#print axioms cross_projected_allT
#print axioms received_any_next
#print axioms cross_generated_family
#print axioms cross_actual_object_spec
end StockLazyUnifiedFront.ScopeCredit

