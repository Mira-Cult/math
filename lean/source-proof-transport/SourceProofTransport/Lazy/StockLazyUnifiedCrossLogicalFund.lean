import SourceProofTransport.Lazy.StockLazyUnifiedSelectedFamily

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (rigidEq appendZig)
open StockArithmeticTerminal (badPositive)

variable {R : Root} {k : Nat} {hk : 1 < k}

def crossNot (X : CoreTests R k) : CoreTests R k where
  admits := fun {_ a} p =>
    match a,p with
    | .neg _b,.deny q => CrossNeg (hk:=hk) X q
    | _,_ => False
  lift := by
    intro C a p row h
    cases p with
    | deny q => exact crossNeg_future h (.snoc (.id _) row)
    | _ => exact h

def crossAnd (X Y : CoreTests R k) : CoreTests R k where
  admits := fun {_ a} p =>
    match a,p with
    | .conj _b _c,.pair u v => CrossPos (hk:=hk) X u ∧ CrossPos (hk:=hk) Y v
    | _,_ => False
  lift := by
    intro C a p row h
    cases p with
    | pair u v => exact ⟨crossPos_future h.1 (.snoc (.id _) row),crossPos_future h.2 (.snoc (.id _) row)⟩
    | _ => exact h

theorem cross_deny {a : E} {C : Frame} {X : CoreTests R k} {q : CCell R k C (neg a)}
    (h : CrossNeg (hk:=hk) X q) : CoreBase (crossNot (hk:=hk) X) (.neg a) (.deny q) :=
  CoreBase.core (.deny q) h

theorem cross_pair {a b : E} {C : Frame} {X Y : CoreTests R k}
    {p : CCell R k C (pos a)} {q : CCell R k C (pos b)}
    (h : CrossPos (hk:=hk) X p) (j : CrossPos (hk:=hk) Y q) :
    CoreBase (crossAnd (hk:=hk) X Y) (.conj a b) (.pair p q) :=
  CoreBase.core (.pair p q) ⟨h,j⟩

theorem cross_affirm {a : E} {C : Frame} {X : CoreTests R k} {p : CCell R k C (pos a)}
    (valid : CrossPos (hk:=hk) X p) : CrossNeg (hk:=hk) (crossNot (hk:=hk) X) (.affirm p) := by
  intro D w b test good n z
  rw [Future.affirm]
  cases good with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | core core good =>
    have exactForm := rigidEq z core.rigid (show rootBeta (.neg a) = none by rfl)
    subst b
    cases core with
    | deny q =>
      exact accessible_go hk (y:=samePlay (w.cell p) q) rfl (valid w q good (.nil _))

theorem cross_notT_candidate {a : E} {C : Frame} {X : CoreTests R k}
    {p : CCell R k C (pos (.neg a))} (valid : CrossPos (hk:=hk) (crossNot (hk:=hk) X) p) :
    CrossNeg (hk:=hk) X (.negOut p) := by
  intro D w b test good n z
  rw [Future.negOut]
  cases good with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | core core good =>
    let path := appendZig z (.nil a)
    have arg : CrossNeg (hk:=hk) (crossNot (hk:=hk) X) (.affirm (.castP path core.value)) :=
      cross_affirm (crossPos_cast path (crossBase_positive (hk:=hk) (.core core good)))
    refine accessible_go hk (y:=samePlay (w.cell p) (.affirm (.castP path core.value))) ?_
      (valid w _ arg (.nil _))
    cases core <;> rfl

theorem cross_notF_candidate {a : E} {C : Frame} {X : CoreTests R k}
    {q : CCell R k C (neg (.neg a))} (valid : CrossNeg (hk:=hk) (crossNot (hk:=hk) X) q) :
    CrossPos (hk:=hk) X (.posOut q) := by
  intro D w b p good n z
  rw [Future.posOut]
  let supplied := receivedNeg p z
  exact accessible_go hk (y:=samePlay (.deny supplied) (w.cell q)) rfl
    (valid w _ (cross_deny (crossNeg_receive p z good)) (.nil _))

theorem cross_split {a b : E} {C F : Frame} {l r : Role}
    (X Y : CoreTests R k) (P : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F))
    (g : Env (Code R k) k C F)
    (body : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a)) (q : CCell R k D (pos b)),
      CrossPos (hk:=hk) X p → CrossPos (hk:=hk) Y q →
      accessible hk (.exec P (.cons p (.cons q (w.env g))))) :
    CrossNeg (hk:=hk) (crossAnd (hk:=hk) X Y) (.split P g) := by
  intro D w c test good n z
  rw [Future.split]
  cases good with
  | neutral read =>
    intro old
    exact False.elim (badPositive old _ read.mem)
  | core core good =>
    have exactForm := rigidEq z core.rigid (show rootBeta (.conj a b) = none by rfl)
    subst c
    cases core with
    | pair p q =>
      exact accessible_go hk (y:=.exec P (.cons p (.cons q (w.env g)))) rfl (body w p q good.1 good.2)

theorem Future.clos {a : E} {C D F : Frame} {l : Role}
    (w : Future C D) (P : Code R k (⟨l,neg a⟩::F)) (g : Env (Code R k) k C F) :
    w.cell (.clos P g) = .clos P (w.env g) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.clos P g)).lift row = _
    rw [ih]
    rfl

theorem cross_closure {a : E} {C F : Frame} {l : Role}
    (X : CoreTests R k) (P : Code R k (⟨l,neg a⟩::F)) (g : Env (Code R k) k C F)
    (body : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)),
      CrossNeg (hk:=hk) X q → accessible hk (.exec P (.cons q (w.env g)))) :
    CrossPos (hk:=hk) X (.clos P g) := by
  intro D w b q good n z
  rw [Future.clos]
  exact accessible_go hk (y:=.exec P (.cons (receivedNeg q z) (w.env g))) rfl
    (body w _ (crossNeg_receive q z good))

theorem cross_cut_fund {a : E} {C F : Frame} {l r : Role}
    (X : CoreTests R k) (code : Code R k F) (wf : a.kind k [] = some .fm)
    (L : Code R k (⟨l,neg a⟩::F)) (T : Code R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.cut a l r wf L T))
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)),
      CrossNeg (hk:=hk) X q → accessible hk (.exec L (.cons q (w.env g))))
    (right : CrossPos (hk:=hk) X (.clos L g) → accessible hk (.exec T (.cons (.clos L g) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec T (.cons (.clos L g) g))
  · rw [next,actual]; rfl
  · exact right (cross_closure X L g left)

theorem cross_andF_fund {a b : E} {C F : Frame} {l r z : Role}
    (X Y : CoreTests R k) (code : Code R k F) (read : Read F z (neg (.conj a b)))
    (L : Code R k (⟨l,neg a⟩::F)) (T : Code R k (⟨r,neg b⟩::F))
    (g : Env (Code R k) k C F) (actual : revealHead hk code = .rule (.andF a b l r read L T))
    (held : CrossNeg (hk:=hk) (crossAnd (hk:=hk) X Y) (g.read read))
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)),
      CrossNeg (hk:=hk) X q → accessible hk (.exec L (.cons q (w.env g))))
    (right : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg b)),
      CrossNeg (hk:=hk) Y q → accessible hk (.exec T (.cons q (w.env g)))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=samePlay (.pair (.clos L g) (.clos T g)) (g.read read))
  · rw [next,actual]; rfl
  · exact held (.id _) _ (cross_pair (cross_closure X L g left) (cross_closure Y T g right)) (.nil _)

theorem cross_andT_fund {a b : E} {C F : Frame} {l r z : Role}
    (X Y : CoreTests R k) (code : Code R k F) (read : Read F z (pos (.conj a b)))
    (P : Code R k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.andT a b l r read P))
    (held : CrossPos (hk:=hk) (crossAnd (hk:=hk) X Y) (g.read read))
    (body : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a)) (q : CCell R k D (pos b)),
      CrossPos (hk:=hk) X p → CrossPos (hk:=hk) Y q →
      accessible hk (.exec P (.cons p (.cons q (w.env g))))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=samePlay (g.read read) (.split P g))
  · rw [next,actual]; rfl
  · exact held (.id _) _ (cross_split X Y P g body) (.nil _)

theorem cross_notT_fund {a : E} {C F : Frame} {r z : Role}
    (X : CoreTests R k) (code : Code R k F) (h : Read F r (pos (.neg a)))
    (P : Code R k (⟨z,neg a⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.notT a z h P))
    (held : CrossPos (hk:=hk) (crossNot (hk:=hk) X) (g.read h))
    (body : CrossNeg (hk:=hk) X (.negOut (g.read h)) →
      accessible hk (.exec P (.cons (.negOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.negOut (g.read h)) g))
  · rw [next,actual]; rfl
  · exact body (cross_notT_candidate held)

theorem cross_notF_fund {a : E} {C F : Frame} {r z : Role}
    (X : CoreTests R k) (code : Code R k F) (h : Read F r (neg (.neg a)))
    (P : Code R k (⟨z,pos a⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.notF a z h P))
    (held : CrossNeg (hk:=hk) (crossNot (hk:=hk) X) (g.read h))
    (body : CrossPos (hk:=hk) X (.posOut (g.read h)) →
      accessible hk (.exec P (.cons (.posOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.posOut (g.read h)) g))
  · rw [next,actual]; rfl
  · exact body (cross_notF_candidate held)

#print axioms cross_notT_fund
#print axioms cross_notF_fund
#print axioms cross_notF_candidate
#print axioms cross_cut_fund
#print axioms cross_andF_fund
#print axioms cross_andT_fund
end StockLazyUnifiedFront.ScopeCredit

