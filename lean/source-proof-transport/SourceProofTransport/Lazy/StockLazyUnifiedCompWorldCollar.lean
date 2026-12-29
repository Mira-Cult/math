import SourceProofTransport.Source.StockChosenCompTypedPack
import SourceProofTransport.Lazy.StockLazyUnifiedOriginalWorldPull

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Request)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Algebra Objects Stack eval visible push)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem selected_semantics_exact {s : Nat} {C : Frame} {a t : E}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    (p : CCell R k C (pos (E.all s a)))
    (held : CrossPos (hk:=hk) (selectedAlls (hk:=hk) (sourceInstances M ρ σ s a sorts)) p) :
    CrossPos (hk:=hk) (eval M ρ σ (E.plug t 0 a)).2 (.specOut t ht p) := by
  let d := concreteObject M ρ σ s t
  have packed := (concreteObject_exact M ρ σ sorts (OK.ofCheck ht)).1
  rw [ScopedSem.instanceAt sorts matrix (OK.ofCheck ht),packed]
  intro D w b q valid n z
  exact selected_spec (sourceInstances M ρ σ s a sorts) ht d ⟨ht,rfl,exactView⟩ p held w q valid z

theorem crossPos_exact_index {C : Frame} {A B : E}
    (stamp : E → E) (tests : E → CoreTests R k) (e : A = B)
    (p : CCell R k C (pos (stamp A))) (good : CrossPos (hk:=hk) (tests A) p) :
    CrossPos (hk:=hk) (tests B) (Eq.mp (congrArg (fun x => CCell R k C (pos (stamp x))) e) p) := by
  cases e
  exact good

theorem cast_bound_exec {C F : Frame} {r : Role} {A B : E}
    (e : A = B) (P : Code R k (⟨r,pos (.neg B)⟩::F))
    (p : CCell R k C (pos (.neg A))) (g : Env (Code R k) k C F)
    (isRule : ∃ next, revealHead hk P = .rule next)
    (h : accessible hk (.exec P (.cons (Eq.mp (congrArg (fun x => CCell R k C (pos (.neg x))) e) p) g))) :
    accessible hk (.exec (Code.cast (congrArg (fun x => (⟨r,pos (.neg x)⟩::F : Frame)) e.symm) P)
      (.cons p g)) := by
  cases e
  apply accessible_same_next _ h
  obtain ⟨rule,actual⟩ := isRule
  simp only [next,revealHead,actual]
  rfl

/-- Original canonical package collar with precisely scoped Good and
Spec children. Every captured field is from the same actual g and
selected witness w; branch roles are individually bound. The two
literal-body IHs remain distinct, and terminal success is not assumed. -/
theorem comp_world_collar
    {C F : Frame} {s : Nat} {a w G S : E} {root zn zi zp lg ls : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (matrix : OK k [s] a .fm) (ht : w.kind k [] = some (.obj s))
    (view : paint (visible ρ) w = w) (shape : E.plug w 0 a = .conj G S)
    (code : Code R k F) (port : Read F root (neg (.neg (E.all s (.neg a)))))
    (step1 : Code R k (⟨zn,pos (E.all s (.neg a))⟩::F))
    (step2 : Code R k (⟨zi,pos (.neg (.conj G S))⟩::⟨zn,pos (E.all s (.neg a))⟩::F))
    (fork : Code R k (⟨zp,neg (.conj G S)⟩::⟨zi,pos (.neg (.conj G S))⟩::⟨zn,pos (E.all s (.neg a))⟩::F))
    (L : Code R k (⟨lg,neg G⟩::⟨zp,neg (.conj G S)⟩::⟨zi,pos (.neg (.conj G S))⟩::⟨zn,pos (E.all s (.neg a))⟩::F))
    (T : Code R k (⟨ls,neg S⟩::⟨zp,neg (.conj G S)⟩::⟨zi,pos (.neg (.conj G S))⟩::⟨zn,pos (E.all s (.neg a))⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual0 : revealHead hk code = .rule (.notF (E.all s (.neg a)) zn port step1))
    (actual1 : revealHead hk step1 = .rule (.allT s (.neg a) w zi ⟨0,rfl⟩ ht
      (Code.cast (congrArg (fun x => (⟨zi,pos (.neg x)⟩::⟨zn,pos (E.all s (.neg a))⟩::F : Frame)) shape.symm) step2)))
    (actual2 : revealHead hk step2 = .rule (.notT (.conj G S) zp ⟨0,rfl⟩ fork))
    (actual3 : revealHead hk fork = .rule (.andF G S lg ls ⟨0,rfl⟩ L T))
    (outer : let M := orientedAlgebra R k hk
      Included (crossNot (hk:=hk) (selectedAlls (hk:=hk) (sourceInstances M ρ σ s (.neg a) sorts)))
        (world.read port).candidate)
    (leaves : let M := orientedAlgebra R k hk
      let universal : CCell R k C (pos (E.all s (.neg a))) := .posOut (g.read port)
      let instCell : CCell R k C (pos (.neg (.conj G S))) :=
        Eq.mp (congrArg (fun x => CCell R k C (pos (.neg x))) shape) (.specOut w ht universal)
      let tail := Env.cons (r:=⟨zp,neg (.conj G S)⟩) (.negOut instCell)
        (Env.cons (r:=⟨zi,pos (.neg (.conj G S))⟩) instCell
          (Env.cons (r:=⟨zn,pos (E.all s (.neg a))⟩) universal g))
      (∀ {D : Frame} (v : Future C D) (q : CCell R k D (neg G)),
        CrossNeg (hk:=hk) (eval M ρ σ G).2 q → accessible hk (.exec L (.cons q (v.env tail)))) ∧
      (∀ {D : Frame} (v : Future C D) (q : CCell R k D (neg S)),
        CrossNeg (hk:=hk) (eval M ρ σ S).2 q → accessible hk (.exec T (.cons q (v.env tail))))) :
    accessible hk (.exec code g) := by
  let M := orientedAlgebra R k hk
  apply cross_notF_fund (selectedAlls (hk:=hk) (sourceInstances M ρ σ s (.neg a) sorts)) code port step1 g actual0
  · exact cross_neg_antitone outer (world.read port).realizes
  · intro supplied
    let u : CCell R k C (pos (E.all s (.neg a))) := .posOut (g.read port)
    let t : CCell R k C (pos (.neg (.conj G S))) :=
      Eq.mp (congrArg (fun x => CCell R k C (pos (.neg x))) shape) (.specOut w ht u)
    let env1 := Env.cons (r:=⟨zn,pos (E.all s (.neg a))⟩) u g
    let env2 := Env.cons (r:=⟨zi,pos (.neg (.conj G S))⟩) t env1
    have inst : CrossPos (hk:=hk) (crossNot (hk:=hk)
        (crossAnd (hk:=hk) (eval M ρ σ G).2 (eval M ρ σ S).2)) t := by
      have moved : CrossPos (hk:=hk) (eval M ρ σ (E.plug w 0 (.neg a))).2 (.specOut w ht u) :=
        selected_semantics_exact M ρ σ sorts (.neg matrix) ht view u supplied
      change CrossPos (hk:=hk) (eval M ρ σ (.neg (E.plug w 0 a))).2
        (.specOut (a:=.neg a) w ht u) at moved
      intro D d b q valid n z
      exact crossPos_exact_index E.neg (fun x => (eval M ρ σ (.neg x)).2) shape _ moved d q valid z
    have child : accessible hk (.exec step2 env2) := by
      apply cross_notT_fund (crossAnd (hk:=hk) (eval M ρ σ G).2 (eval M ρ σ S).2) step2
        ⟨0,rfl⟩ fork env2 actual2 inst
      intro demand
      exact cross_andF_fund (eval M ρ σ G).2 (eval M ρ σ S).2 fork ⟨0,rfl⟩ L T _ actual3
        demand (fun v q h => leaves.1 v q h) (fun v q h => leaves.2 v q h)
    have rooted : accessible hk (.exec step1 env1) := by
      have step := cast_bound_exec shape step2 (.specOut w ht u) env1 ⟨_,actual2⟩ child
      apply accessible_go hk _ step
      rw [next,actual1]
      rfl
    exact rooted

#print axioms selected_semantics_exact
#print axioms comp_world_collar
end StockLazyUnifiedFront.ScopeCredit

