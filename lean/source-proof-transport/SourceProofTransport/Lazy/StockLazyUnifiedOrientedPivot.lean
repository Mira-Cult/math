import SourceProofTransport.Lazy.StockLazyUnifiedNestedOccurrence

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open ScopedSem (Objects Stack eval visible pullNames)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- A producer ready at A can interact with a consumer ready at B only
in the direction of this inclusion. It is verified for their exact
indexed occurrences, not inferred from matching printed formulae. -/
theorem oriented_play {C : Frame} {a b : E} {n : Nat}
    {p : CCell R k C (pos a)} {q : CCell R k C (neg b)}
    (producer : Occurrence p hk) (consumer : Occurrence q hk)
    (aligned : Included producer.candidate consumer.candidate) (z : Zig rootBeta a b n) :
    accessible hk (.play p q z) :=
  producer.realizes (.id _) q (cross_neg_antitone aligned consumer.realizes) z

def Occurrence.restrictDemand {C : Frame} {a : E} {q : CCell R k C (neg a)}
    (o : Occurrence q hk) (X : CoreTests R k) (h : Included X o.candidate) : Occurrence q hk :=
  ⟨X,cross_neg_antitone h o.realizes⟩

/-- The actual source Cut records two distinct lexical roles and their
real generated child bodies. One scoped pivot interpretation is
allocated as immutable proof metadata, not a pair of activation grants.
The old consumer may demand a safely larger test at its own port. -/
theorem original_oriented_cut {C F : Frame} {a : E} {l r : Role}
    (source : Handle R k F) (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (wf : a.kind k [] = some .fm)
    (compiled : originalHead hk source = .rule (.cut a l r wf (.view L) (.view T)))
    (X Y : CoreTests R k) (aligned : Included X Y)
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a))
      (actualDemand : Occurrence q hk), actualDemand.candidate = X →
      OccurrenceEnv hk (.cons (r:=⟨l,neg a⟩) q (w.env g)) →
      accessible hk (.exec (.view L) (.cons q (w.env g))))
    (right : ∀ (actualOffer : Occurrence (.clos (.view L) g) hk), actualOffer.candidate = Y →
      OccurrenceEnv hk (.cons (r:=⟨r,pos a⟩) (.clos (.view L) g) g) →
      accessible hk (.exec (.view T) (.cons (.clos (.view L) g) g))) :
    accessible hk (.exec (.authored source) g) := by
  refine accessible_go hk (original_cut_custody hk source L T g wf compiled).1 ?_
  have offer : CrossPos (hk:=hk) X (.clos (.view L) g) := by
    apply cross_closure
    intro D w q admissible
    let d : Occurrence q hk := ⟨X,admissible⟩
    exact left w q d rfl (.cons d (world.future w))
  let o : Occurrence (.clos (.view L) g) hk := ⟨Y,cross_pos_monotone aligned offer⟩
  exact right o rfl (.cons o world)

/-- The handwritten caller tag contributes nothing. An exact actual
negative input, at its own ordered port, is transported once along the
actual receiver Zig into the original closure's saved environment. -/
theorem original_owned_handoff {C F : Frame} {a b : E} {l : Role} {n : Nat}
    (P : Code R k (⟨l,neg a⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (q : CCell R k C (neg b)) (held : Occurrence q hk)
    (z : Zig rootBeta a b n) (X : CoreTests R k) (aligned : Included X held.candidate)
    (body : ∀ d : Occurrence (receivedNeg q z) hk, d.candidate = X →
      OccurrenceEnv hk (.cons (r:=⟨l,neg a⟩) (receivedNeg q z) g) →
      accessible hk (.exec P (.cons (receivedNeg q z) g))) :
    accessible hk (.play (.clos P g) q z) := by
  apply accessible_go hk (actual_handed_closure hk P g q z)
  let d := (held.restrictDemand X aligned).receive z
  exact body d rfl (.cons d world)

theorem world_notT {a : E} {C F : Frame} {r z : Role}
    (X : CoreTests R k) (code : Code R k F) (h : Read F r (pos (.neg a)))
    (P : Code R k (⟨z,neg a⟩::F)) (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.notT a z h P))
    (port : Included (world.read h).candidate (crossNot (hk:=hk) X))
    (body : OccurrenceEnv hk (.cons (r:=⟨z,neg a⟩) (.negOut (g.read h)) g) →
      accessible hk (.exec P (.cons (.negOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply cross_notT_fund X code h P g actual
  · exact cross_pos_monotone port (world.read h).realizes
  · intro neg
    exact body (.cons ⟨X,neg⟩ world)

theorem world_notF {a : E} {C F : Frame} {r z : Role}
    (X : CoreTests R k) (code : Code R k F) (h : Read F r (neg (.neg a)))
    (P : Code R k (⟨z,pos a⟩::F)) (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.notF a z h P))
    (port : Included (crossNot (hk:=hk) X) (world.read h).candidate)
    (body : OccurrenceEnv hk (.cons (r:=⟨z,pos a⟩) (.posOut (g.read h)) g) →
      accessible hk (.exec P (.cons (.posOut (g.read h)) g))) :
    accessible hk (.exec code g) := by
  apply cross_notF_fund X code h P g actual
  · exact cross_neg_antitone port (world.read h).realizes
  · intro pos
    exact body (.cons ⟨X,pos⟩ world)

theorem world_andT {a b : E} {C F : Frame} {r z l : Role}
    (X Y : CoreTests R k) (code : Code R k F) (h : Read F r (pos (.conj a b)))
    (P : Code R k (⟨z,pos a⟩::⟨l,pos b⟩::F)) (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.andT a b z l h P))
    (port : Included (world.read h).candidate (crossAnd (hk:=hk) X Y))
    (body : ∀ {D : Frame} (w : Future C D) (p : CCell R k D (pos a)) (q : CCell R k D (pos b)),
      ∀ (v : Occurrence p hk) (u : Occurrence q hk), v.candidate = X → u.candidate = Y →
      OccurrenceEnv hk (.cons (r:=⟨z,pos a⟩) p (.cons (r:=⟨l,pos b⟩) q (w.env g))) →
      accessible hk (.exec P (.cons p (.cons q (w.env g))))) :
    accessible hk (.exec code g) := by
  apply cross_andT_fund X Y code h P g actual
  · exact cross_pos_monotone port (world.read h).realizes
  · intro D w p q hp hq
    exact body w p q ⟨X,hp⟩ ⟨Y,hq⟩ rfl rfl (.cons ⟨X,hp⟩ (.cons ⟨Y,hq⟩ (world.future w)))

theorem world_andF {a b : E} {C F : Frame} {r z l : Role}
    (X Y : CoreTests R k) (code : Code R k F) (h : Read F r (neg (.conj a b)))
    (L : Code R k (⟨z,neg a⟩::F)) (T : Code R k (⟨l,neg b⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.andF a b z l h L T))
    (port : Included (crossAnd (hk:=hk) X Y) (world.read h).candidate)
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a)) (o : Occurrence q hk),
      o.candidate = X → OccurrenceEnv hk (.cons (r:=⟨z,neg a⟩) q (w.env g)) →
      accessible hk (.exec L (.cons q (w.env g))))
    (right : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg b)) (o : Occurrence q hk),
      o.candidate = Y → OccurrenceEnv hk (.cons (r:=⟨l,neg b⟩) q (w.env g)) →
      accessible hk (.exec T (.cons q (w.env g)))) :
    accessible hk (.exec code g) := by
  apply cross_andF_fund X Y code h L T g actual
  · exact cross_neg_antitone port (world.read h).realizes
  · intro D w q admissible
    exact left w q ⟨X,admissible⟩ rfl (.cons ⟨X,admissible⟩ (world.future w))
  · intro D w q admissible
    exact right w q ⟨Y,admissible⟩ rfl (.cons ⟨Y,admissible⟩ (world.future w))

theorem world_fresh {s old : Nat} {C F : Frame} {a : E} {r l : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (code : Code R k F) (read : Read F r (neg (E.all s a)))
    (hf : bound (bracket F) ≤ old)
    (P : Code R k (⟨l,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.fresh s a old l read hf P))
    (port : Included
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
      (world.read read).candidate)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf (room read.mem hf) P g) :
    accessible hk (.exec code g) := by
  let raised := Occurrence.family ρ σ sorts body hf (room read.mem hf) P g ih
  apply accessible_go hk (y:=samePlay (.family hf (room read.mem hf) P g) (g.read read))
  · rw [next,actual]; rfl
  · exact oriented_play raised (world.read read) port (.nil _)

/-- Pure semantic transport for the exact authored compiler paint.
This builds no value or issue in the source machine; the mounted live
slot still supplies the actual occurrence at the current role. -/
theorem paint_pivot_candidate (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {a : E} {B : StockScopeReady.Ren k} (sorts : Typed k (visible ρ)) (f : OK k [] a .fm) :
    (eval (crossAlgebra R k hk) ρ σ (paint (StockScopeReady.lookup B) a)).2 =
      (eval (crossAlgebra R k hk) (pullNames (crossAlgebra R k hk) ρ B) σ a).2 :=
  congrArg Prod.snd (ScopedSem.eval_pull sorts f σ)

#print axioms original_oriented_cut
#print axioms original_owned_handoff
#print axioms world_fresh
#print axioms paint_pivot_candidate
end StockLazyUnifiedFront.ScopeCredit

