import PRAL2BridgeMathlib436.Trajectory.Agreement

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def endHistory (r:Relation 2)(inv:Relation 1):Relation 4 :=
  (body r inv).project (v3 0 2 3)
def endLookup : Relation 4 := .check (projectPR (graphValueCheck lookupLiteral) (v3 1 0 2))
def endBody (r:Relation 2)(inv:Relation 1) : Relation 4 :=
  .and (endHistory r inv) endLookup
def endpoint (r:Relation 2)(inv:Relation 1):Relation 3 := .ex (endBody r inv)

theorem endHistoryRead (r:Relation 2)(inv:Relation 1)(w a n s:Term):
    D T Γ ((endHistory r inv).compile (v4 w a n s)) ↔
    D T Γ ((body r inv).compile (v3 w n s)) := by
  have h:=projectRead (T:=T) (Γ:=Γ) (body r inv) (v3 (0:Fin 4) 2 3) (v4 w a n s)
  rw [mapV3] at h
  exact h

theorem endLookupRead (w a n s:Term):
    D T Γ (endLookup.compile (v4 w a n s))↔D T Γ (graph lookupLiteral (v2 w n) a):=by
  have h:=projectGraphRead (T:=T) (Γ:=Γ) (graphValueCheck lookupLiteral)
    (v3 (1:Fin 4) 0 2) (v4 w a n s) (.num 1)
  rw [mapV3] at h
  exact h.trans (graphValueCheckRead lookupLiteral (v2 w n) a).symm

theorem endIntro (r:Relation 2)(inv:Relation 1)(w a n s:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s)))
    (g:D T Γ (graph lookupLiteral (v2 w n) a)):
    D T Γ ((endpoint r inv).compile (v3 a n s)) := by
  apply existsCompileIntro (endBody r inv) (v3 a n s) w
  change D T Γ (.and ((endHistory r inv).compile (v4 w a n s)) (endLookup.compile (v4 w a n s)))
  exact (under T Γ).and_intro ((endHistoryRead r inv w a n s).mpr h) ((endLookupRead w a n s).mpr g)

theorem withEndpoint (r:Relation 2)(inv:Relation 1)(a n s:Term)(goal:L2.Form)
    (h:D T Γ ((endpoint r inv).compile (v3 a n s)))
    (branch:∀ (Δ:List L2.Form)(w:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ ((body r inv).compile (v3 w n s)) →
      D T Δ (graph lookupLiteral (v2 w n) a)→D T Δ goal):D T Γ goal := by
  apply existsCompileElimFresh (endBody r inv) (v3 a n s) goal h []
  intro w _ _ _ _
  have e:(Fin.cases (.var w) (v3 a n s):Fin 4→Term)=v4 (.var w) a n s:=by
    funext j
    exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.cases rfl (fun u=>Fin.elim0 u) t) z) k) j
  rw [e]
  let Δ:=Γ++[(endBody r inv).compile (v4 (.var w) a n s)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have d:D T Δ ((endBody r inv).compile (v4 (.var w) a n s)) := hyp (by simp [Δ])
  change D T Δ (.and ((endHistory r inv).compile (v4 (.var w) a n s)) (endLookup.compile (v4 (.var w) a n s))) at d
  exact branch Δ (.var w) ext
    ((endHistoryRead r inv (.var w) a n s).mp (mp ((under T Δ).and_left _ _) d))
    ((endLookupRead (.var w) a n s).mp (mp ((under T Δ).and_right _ _) d))

theorem endpointTotal (r:Relation 2)(inv:Relation 1)(s n:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s))):
    D T Γ ((Relation.ex (endpoint r inv)).compile (v2 n s)) := by
  let goal:=(Relation.ex (endpoint r inv)).compile (v2 n s)
  have hist:=allCompileElim (existsHistory r inv) (fun _=>s) n (finiteHistory r inv s total start)
  have e:(Fin.cases n (fun _=>s):Fin 2→Term)=v2 n s:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e] at hist
  apply existsCompileElimFresh (body r inv) (v2 n s) goal hist []
  intro w _ _ _ _
  have ew:(Fin.cases (.var w) (v2 n s):Fin 3→Term)=v3 (.var w) n s:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) k) j
  rw [ew]
  let Δ:=Γ++[(body r inv).compile (v3 (.var w) n s)]
  have h:D T Δ ((body r inv).compile (v3 (.var w) n s)):=hyp (by simp [Δ])
  apply withGraphValue lookupLiteral (v2 (.var w) n) goal []
  intro a _ g
  apply existsCompileIntro (endpoint r inv) (v2 n s) (.var a)
  exact endIntro r inv (.var w) (.var a) n s (weaken h (fun _ hf=>List.mem_append_left _ hf)) g

theorem agreeAt (r:Relation 2)(w v n m s i a b:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (hw:D T Γ ((steps r).compile (v2 w n)))(hv:D T Γ ((steps r).compile (v2 v m)))
    (h:D T Γ (graph lookupLiteral (v2 w .zero) s))
    (k:D T Γ (graph lookupLiteral (v2 v .zero) s))
    (ln:D T Γ (.lt i (.succ n)))(lm:D T Γ (.lt i (.succ m)))
    (ga:D T Γ (graph lookupLiteral (v2 w i) a))
    (gb:D T Γ (graph lookupLiteral (v2 v i) b)) :
    D T Γ (.eq a b) := by
  have g:=allCompileElim agree (v4 w v n m) i (trajectoryAgreement r w v n m s fn hw hv h k)
  have e:(Fin.cases i (v4 w v n m):Fin 5→Term)=v5 i w v n m:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) k) j
  rw [e] at g
  change D T Γ (.imp (commonGuard.compile (v5 i w v n m)) (equalPoint.compile (v5 i w v n m))) at g
  exact (pointRead i w v n m a b ga gb).mp (mp g ((boundRead i w v n m).mpr ⟨ln,lm⟩))

theorem endpointSingle (r:Relation 2)(inv:Relation 1)(s n a b:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (ea:D T Γ ((endpoint r inv).compile (v3 a n s)))
    (eb:D T Γ ((endpoint r inv).compile (v3 b n s))):
    D T Γ (.eq a b) := by
  apply withEndpoint r inv a n s _ ea
  intro Δ w ext hw ga
  apply withEndpoint r inv b n s _ (weaken eb ext)
  intro Ψ v ext2 hv gb
  have ext3:∀ f∈Γ,f∈Ψ:=fun f hf=>ext2 f (ext f hf)
  have hw':=weaken hw ext2
  exact agreeAt r w v n n s n a b (weaken fn ext3)
    (historyEdges r inv w n s hw') (historyEdges r inv v n s hv)
    (historyInit r inv w n s hw') (historyInit r inv v n s hv)
    (ltSuccFromEq (eqRefl _)) (ltSuccFromEq (eqRefl _)) (weaken ga ext2) gb

theorem endpointInvariant (r:Relation 2)(inv:Relation 1)(s n a:Term)
    (ea:D T Γ ((endpoint r inv).compile (v3 a n s))):
    D T Γ (inv.compile (fun _=>a)) := by
  apply withEndpoint r inv a n s _ ea
  intro Δ w _ hw ga
  exact historyLast r inv w n s a hw ga

theorem endpointStep (r:Relation 2)(inv:Relation 1)(s n a b:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (ea:D T Γ ((endpoint r inv).compile (v3 a n s)))
    (eb:D T Γ ((endpoint r inv).compile (v3 b (.succ n) s))):
    D T Γ (r.compile (v2 a b)) := by
  apply withEndpoint r inv a n s _ ea
  intro Δ w ext hw ga
  apply withEndpoint r inv b (.succ n) s _ (weaken eb ext)
  intro Ψ v ext2 hv gb
  apply withGraphValue lookupLiteral (v2 v n) (r.compile (v2 a b)) []
  intro c _ gc
  let Ω:=Ψ++[graph lookupLiteral (v2 v n) (.var c)]
  have ex3:∀ f∈Ψ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
  have ex4:∀ f∈Δ,f∈Ω:=fun f hf=>ex3 f (ext2 f hf)
  have ex5:∀ f∈Γ,f∈Ω:=fun f hf=>ex4 f (ext f hf)
  have hw':=weaken hw ex4
  have hv':=weaken hv ex3
  have e:=agreeAt r w v n (.succ n) s n a (.var c) (weaken fn ex5)
    (historyEdges r inv w n s hw') (historyEdges r inv v (.succ n) s hv')
    (historyInit r inv w n s hw') (historyInit r inv v (.succ n) s hv')
    (ltSuccFromEq (eqRefl _)) (ltSuccRight (ltSuccFromEq (eqRefl _))) (weaken ga ex4) gc
  have hx:=graphEqOutput lookupLiteral (v2 v n) (eqSymm e) gc
  exact stepsAt r v (.succ n) n a b (historyEdges r inv v (.succ n) s hv')
    (ltSuccFromEq (eqRefl _)) hx (weaken gb ex3)

#print axioms endpointTotal
#print axioms endpointSingle
#print axioms endpointInvariant
#print axioms endpointStep
end L2Logic.Arithmetized.Trajectory
