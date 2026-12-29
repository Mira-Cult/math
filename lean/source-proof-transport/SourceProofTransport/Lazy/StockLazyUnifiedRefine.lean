import GuardedSequentEditor.Interaction.Play
import SourceProofTransport.Lazy.StockLazyUnifiedCommand

set_option warningAsError true

namespace StockLazyUnifiedPlay
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig)
open StockLazyUnifiedCell StockLazyUnifiedCommand

universe u
variable {Code : Frame → Type u}

abbrev Picture (Code : Frame → Type u) (k : Nat) := ∀ {F}, Code F → StockReadyAll.SourceTree k F

structure ScopePicture {k : Nat} (ops : ScopeOps Code k) (f : Picture Code k) : Prop where
  rebase : ∀ {F : Frame} {s old : Nat} {a : E} {r : Role}
    (p : Code (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (hp : bound (bracket F) ≤ old) (ha : a.roof ≤ old) (n : Nat),
      f (ops.rebase p hp ha n) = StockScopeReady.rebase (f p) hp ha n
  specialize : ∀ {F : Frame} {s old : Nat} {a t : E} {r : Role}
    (p : Code (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (hp : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (ht : t.kind k [] = some (.obj s)),
      f (ops.specialize p hp ha ht) = StockScopeReady.specialize (f p) hp ha ht

def PCore.picture {k : Nat} {C : Frame} {a : E} (p : PCore Code k C a) (f : Picture Code k) :
    StockReadyAll.PCore k C a :=
  match p with
  | .pair u v => .pair (u.picture f) (v.picture f)
  | .family h j K g => .family h j (f K) (g.picture f)
  | .deny n => .deny (n.picture f)
  | .line d => .line d

def NCore.picture {k : Nat} {C : Frame} {a : E} (p : NCore Code k C a) (f : Picture Code k) :
    StockReadyAll.NCore k C a :=
  match p with
  | .split K g => .split (f K) (g.picture f)
  | .request t h p => .request t h (p.picture f)
  | .affirm p => .affirm (p.picture f)
  | .takeLine d => .takeLine (d.picture f)
  | .stop => .stop

def PHead.picture {k : Nat} {C : Frame} {a : E} (p : PHead Code k C a) (f : Picture Code k) :
    StockReadyAll.PHead k C a :=
  match p with
  | .neutral h => .neutral h
  | .clos K g => .suspend (f K) (g.picture f)
  | .posOut v => .posOut (v.picture f)
  | .specOut t h v => .specOut t h (v.picture f)
  | .core p => .core (p.picture f)

def NHead.picture {k : Nat} {C : Frame} {a : E} (p : NHead Code k C a) (f : Picture Code k) :
    StockReadyAll.NHead k C a :=
  match p with
  | .neutral h => .neutral h
  | .negOut p => .negOut (p.picture f)
  | .core p => .core (p.picture f)

def ViewOf.picture {k : Nat} {C : Frame} {m : Signed} (v : ViewOf Code k C m) (f : Picture Code k) :
    StockReadyAll.ViewOf k C m :=
  match m with
  | .pos _ => ⟨v.base,v.n,v.path,v.head.picture f⟩
  | .neg _ => ⟨v.base,v.n,v.path,v.head.picture f⟩

def Action.picture {k : Nat} {C : Frame} (a : Action Code k C) (f : Picture Code k) :
    StockReadyAll.Action k C :=
  match a with
  | .go c => .go (c.picture f)
  | .andT a b l r h c => .andT a b l r h (c.picture f)
  | .andF a b l r h c d => .andF a b l r h (c.picture f) (d.picture f)
  | .fresh s a n r h w c => .fresh s a n r h w (c.picture f)
  | .betaT s a t r h c => .betaT s a t r h (c.picture f)
  | .betaF s a t r h c => .betaF s a t r h (c.picture f)
  | .notT a r h c => .notT a r h (c.picture f)
  | .notF a r h c => .notF a r h (c.picture f)
  | .allT s a t r h w c => .allT s a t r h w (c.picture f)
  | .done p h => .done p h
  | .identity p q => .identity p q

mutual
theorem cellLiftPicture {k : Nat} {C : Frame} {m : Signed} (v : Cell Code k C m) (r : Row)
    (f : Picture Code k) : (v.lift r).picture f = (v.picture f).lift r :=
  match v with
  | .clos _ g | .split _ g | .family _ _ _ g => by
    simp only [Cell.lift,Cell.picture,StockReadyAll.Value.lift,envLiftPicture g r f]
  | .pair p q => by
    simp only [Cell.lift,Cell.picture,StockReadyAll.Value.lift,cellLiftPicture p r f,cellLiftPicture q r f]
  | .deny q | .affirm q | .negOut q | .posOut q | .specOut _ _ q | .request _ _ q
  | .castP _ q | .castN _ q => by
    simp only [Cell.lift,Cell.picture,StockReadyAll.Value.lift,cellLiftPicture q r f]
  | .takeLine j => by
    simp only [Cell.lift,Cell.picture,StockReadyAll.Value.lift,kontLiftPicture j r f]
  | .neutral _ | .line _ | .stop => rfl
termination_by structural v

theorem envLiftPicture {k : Nat} {C F : Frame} (g : Env Code k C F) (r : Row)
    (f : Picture Code k) : (g.lift r).picture f = (g.picture f).lift r :=
  match g with
  | .nil => rfl
  | .cons p t => by
    simp only [Env.lift,Env.picture,StockReadyAll.Env.lift,cellLiftPicture p r f,envLiftPicture t r f]
termination_by structural g

theorem kontLiftPicture {k : Nat} {C : Frame} {x y : E} (j : Kont Code k C x y) (r : Row)
    (f : Picture Code k) : (j.lift r).picture f = (j.picture f).lift r :=
  match j with
  | .use p => by simp only [Kont.lift,Kont.picture,StockReadyAll.LineK.lift,cellLiftPicture p r f]
  | .refute _ => rfl
  | .sym q | .succ q | .inj q | .transR _ q | .addR _ q | .mulR _ q => by
    simp only [Kont.lift,Kont.picture,StockReadyAll.LineK.lift,kontLiftPicture q r f]
  | .transL _ g q | .addL _ g q | .mulL _ g q => by
    simp only [Kont.lift,Kont.picture,StockReadyAll.LineK.lift,envLiftPicture g r f,kontLiftPicture q r f]
termination_by structural j
end

theorem pcoreValue {k : Nat} {C : Frame} {a : E} (p : PCore Code k C a) (f : Picture Code k) :
    (p.value).picture f = (p.picture f).value := by cases p <;> rfl

theorem ncoreValue {k : Nat} {C : Frame} {a : E} (p : NCore Code k C a) (f : Picture Code k) :
    (p.value).picture f = (p.picture f).value := by cases p <;> rfl

theorem pheadValue {k : Nat} {C : Frame} {a : E} (p : PHead Code k C a) (f : Picture Code k) :
    (p.value).picture f = (p.picture f).value := by cases p <;> first | rfl | exact pcoreValue _ f

theorem nheadValue {k : Nat} {C : Frame} {a : E} (p : NHead Code k C a) (f : Picture Code k) :
    (p.value).picture f = (p.picture f).value := by cases p <;> first | rfl | exact ncoreValue _ f

theorem signedViewPicture {k : Nat} {C : Frame} {m : Signed} (p : Cell Code k C m) (f : Picture Code k) :
    (signedView p).picture f = StockReadyAll.signedView (p.picture f) :=
  match p with
  | @Cell.neutral _ _ _ (.pos _) _ _ | @Cell.neutral _ _ _ (.neg _) _ _
  | .clos .. | .posOut .. | .negOut .. | .specOut .. | .pair .. | .family ..
  | .deny .. | .line .. | .split .. | .request .. | .affirm .. | .takeLine .. | .stop => rfl
  | .castP z w => by
    have h := signedViewPicture w f
    change StockReadyAll.View.mk (signedView w).base _ (appendZig (signedView w).path z) ((signedView w).head.picture f) =
      StockReadyAll.View.mk (StockReadyAll.signedView (w.picture f)).base _
        (appendZig (StockReadyAll.signedView (w.picture f)).path z) (StockReadyAll.signedView (w.picture f)).head
    rw [← h]; rfl
  | .castN z w => by
    have h := signedViewPicture w f
    change StockReadyAll.View.mk (signedView w).base _ (appendZig (signedView w).path z) ((signedView w).head.picture f) =
      StockReadyAll.View.mk (StockReadyAll.signedView (w.picture f)).base _
        (appendZig (StockReadyAll.signedView (w.picture f)).path z) (StockReadyAll.signedView (w.picture f)).head
    rw [← h]; rfl
termination_by structural p

theorem arithPicture {k : Nat} {C F : Frame} {x y : E} (d : ILine k F x y)
    (g : Env Code k C F) (j : Kont Code k C x y) (f : Picture Code k) :
    (arithStep d g j).picture f = StockReadyAll.arithStep d (g.picture f) (j.picture f) := by
  cases d <;> first | rfl | simp only [arithStep,Action.picture,Cmd.picture,readPicture,Cell.picture,StockReadyAll.arithStep]

theorem retLinePicture {k : Nat} {C : Frame} {x y : E} (d : ILine k C x y)
    (j : Kont Code k C x y) (f : Picture Code k) :
    (retLineStep d j).picture f = StockReadyAll.retLineStep d (j.picture f) := by cases j <;> rfl


theorem exposeBetaTPicture {k : Nat} {C : Frame} {r : Role} {a x b : E} {n : Nat}
    (hp : Read C r (pos a)) (edge : rootBeta a = some x)
    (q : Cell Code k C (neg b)) (rest : Zig rootBeta x b n) (f : Picture Code k) :
    (exposeBetaT hp edge q rest).picture f = StockReadyAll.exposeBetaT hp edge (q.picture f) rest := by
  unfold exposeBetaT StockReadyAll.exposeBetaT
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead edge
  cases h0
  cases h1
  simp only [Action.picture,Cmd.picture,cellLiftPicture,Cell.picture,newRole,StockReadyAll.newRole]

theorem exposeBetaFPicture {k : Nat} {C : Frame} {r : Role} {a b y : E} {n : Nat}
    (hn : Read C r (neg b)) (edge : rootBeta b = some y)
    (p : Cell Code k C (pos a)) (rest : Zig rootBeta a y n) (f : Picture Code k) :
    (exposeBetaF hn edge p rest).picture f = StockReadyAll.exposeBetaF hn edge (p.picture f) rest := by
  unfold exposeBetaF StockReadyAll.exposeBetaF
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead edge
  cases h0
  cases h1
  simp only [Action.picture,Cmd.picture,cellLiftPicture,Cell.picture,newRole,StockReadyAll.newRole]

theorem emitPosPicture {k : Nat} {C : Frame} {r : Role} {a : E}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (h : Read C r (neg a))
    (f : Picture Code k) (ok : ScopePicture ops f) :
    (emitPosCore ops p h).picture f = StockReadyAll.emitPosCore (p.picture f) h := by
  cases p <;>
    simp only [emitPosCore,PCore.picture,Action.picture,Cmd.picture,cellLiftPicture,envLiftPicture,Cell.picture,
      Env.picture,StockReadyAll.emitPosCore,newRole,StockReadyAll.newRole,ok.rebase]

theorem emitNegPicture {k : Nat} {C : Frame} {r : Role} {a : E}
    (h : Read C r (pos a)) (q : NCore Code k C a) (f : Picture Code k) :
    (emitNegCore h q).picture f = StockReadyAll.emitNegCore h (q.picture f) := by
  cases q <;>
    simp only [emitNegCore,NCore.picture,Action.picture,Cmd.picture,cellLiftPicture,envLiftPicture,Cell.picture,
      Env.picture,StockReadyAll.emitNegCore,newRole,StockReadyAll.newRole]

theorem coreToNeutralPicture {k : Nat} {C : Frame} {r : Role} {a b : E} {n : Nat}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (h : Read C r (neg b)) (z : Zig rootBeta a b n)
    (f : Picture Code k) (ok : ScopePicture ops f) :
    (coreToNeutral ops p h z).picture f = StockReadyAll.coreToNeutral (p.picture f) h z := by
  unfold coreToNeutral StockReadyAll.coreToNeutral
  obtain ⟨⟨m,walk⟩,ex⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil => exact emitPosPicture ops p h f ok
  | cons e t => rw [exposeBetaFPicture,pcoreValue]

theorem neutralToCorePicture {k : Nat} {C : Frame} {r : Role} {a b : E} {n : Nat}
    (h : Read C r (pos a)) (q : NCore Code k C b) (z : Zig rootBeta a b n) (f : Picture Code k) :
    (neutralToCore h q z).picture f = StockReadyAll.neutralToCore h (q.picture f) z := by
  unfold neutralToCore StockReadyAll.neutralToCore
  obtain ⟨⟨m,walk⟩,ex⟩ := z.toRigid q.rigid
  cases walk with
  | nil => exact emitNegPicture h q f
  | cons e t => rw [exposeBetaTPicture,ncoreValue]

theorem coreToCorePicture {k : Nat} {C : Frame} {a : E}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (q : NCore Code k C a) (f : Picture Code k)
    (ok : ScopePicture ops f) :
    (coreToCore ops p q).picture f = StockReadyAll.coreToCore (p.picture f) (q.picture f) := by
  cases p <;> cases q <;> try rfl
  case family.request s n a Q r hf ha T g t ht v =>
    change StockReadyAll.Action.go (StockReadyAll.Cmd.exec (f (ops.specialize T hf ha ht))
      (.cons (v.picture f) (g.picture f))) =
      .go (.exec (StockScopeReady.specialize (f T) hf ha ht) (.cons (v.picture f) (g.picture f)))
    rw [ok.specialize]

theorem neutralPathsPicture {k : Nat} {C : Frame} {r l : Role} {a b meet : E} {n m : Nat}
    (hp : Read C r (pos a)) (hn : Read C l (neg b))
    (p : Path rootBeta a meet n) (q : Path rootBeta b meet m) (f : Picture Code k) :
    (neutralPaths (Code:=Code) hp hn p q).picture f = StockReadyAll.neutralPaths (k:=k) hp hn p q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons e s => exact exposeBetaFPicture hn e (.neutral hp) (reverseZig (pathZig s)) f
  | cons e s =>
    exact exposeBetaTPicture hp e (.neutral hn) (appendZig (pathZig s) (reverseZig (pathZig q))) f

theorem ncoreTransport {k : Nat} {C : Frame} {a b : E} (q : NCore Code k C b) (e : b = a)
    (f : Picture Code k) :
    (e ▸ q : NCore Code k C a).picture f = (e ▸ q.picture f : StockReadyAll.NCore k C a) := by
  cases e; rfl

theorem headsPicture {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (ops : ScopeOps Code k) (p : PHead Code k C a) (q : NHead Code k C b) (z : Zig rootBeta a b n)
    (f : Picture Code k) (ok : ScopePicture ops f) :
    (heads ops p q z).picture f = StockReadyAll.heads (p.picture f) (q.picture f) z := by
  cases p with
  | neutral hp =>
      cases q with
      | neutral hn => exact neutralPathsPicture hp hn z.valley.left z.valley.right f
      | negOut w => rfl
      | core w => exact neutralToCorePicture hp w z f
  | clos L g =>
      simp only [heads,StockReadyAll.heads,PHead.picture,Action.picture,Cmd.picture,Env.picture,
        Cell.picture,nheadValue]
  | posOut w =>
      simp only [heads,StockReadyAll.heads,PHead.picture,Action.picture,Cmd.picture,
        Cell.picture,nheadValue]
  | specOut t ht w =>
      simp only [heads,StockReadyAll.heads,PHead.picture,Action.picture,Cmd.picture,
        Cell.picture,nheadValue]
  | core w =>
      cases q with
      | neutral hn => exact coreToNeutralPicture ops w hn z f ok
      | negOut v =>
        simp only [heads,StockReadyAll.heads,runNegativeOut,StockReadyAll.runNegativeOut,PHead.picture,
          NHead.picture,Action.picture,Cmd.picture,Cell.picture,pcoreValue]
      | core q =>
        simp only [heads,StockReadyAll.heads,PHead.picture,NHead.picture]
        rw [coreToCorePicture _ _ _ _ ok,ncoreTransport]


theorem playPicture {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (ops : ScopeOps Code k) (p : Cell Code k C (pos a)) (q : Cell Code k C (neg b)) (z : Zig rootBeta a b n)
    (f : Picture Code k) (ok : ScopePicture ops f) :
    (playStep ops p q z).picture f = StockReadyAll.playStep (p.picture f) (q.picture f) z := by
  unfold playStep StockReadyAll.playStep
  rw [← signedViewPicture p f,← signedViewPicture q f]
  exact headsPicture ops (signedView p).head (signedView q).head _ f ok

#print axioms playPicture
#print axioms arithPicture
#print axioms retLinePicture

end StockLazyUnifiedPlay
