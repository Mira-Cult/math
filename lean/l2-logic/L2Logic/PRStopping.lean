import L2Logic.PRGraphScope
import L2Logic.PRGraphCompose
import L2Logic.ArithmeticLeastWitness
import PALogic.PRNumeralProof

/-! Original source calculus instantiation of the single Π1 induction
formula for an arbitrary actual binary PR program, numerical domain,
and comparison. The admitted-domain property is exposed literally. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace L2Logic.ACA0.Context.PRStopping
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
private def v2 {A:Type} (a b:A):Fin 2→A:=Fin.cases a (fun _=>b)
@[simp] private theorem v2zero {A:Type} (a b:A):v2 a b 0=a:=rfl
@[simp] private theorem v2one {A:Type} (a b:A):v2 a b 1=b:=rfl
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def nextProgram (f:PR 2):PR 2:=two f (.proj 0) (inc (.proj 1))
def descendProgram (f r:PR 2):PR 2:=two r (nextProgram f) f
def F (f:PR 2)(n a:Term):L2.Form:=graph f (v2 (.var 4) n) a
def Dom (d:PR 1)(a:Term):L2.Form:=graph d (fun _=>a) (.num 1)
def Below (r:PR 2)(a b:Term):L2.Form:=graph r (v2 a b) (.num 1)
def avoid (f:PR 2)(a:Term):L2.Form:=.all0 0 (.neg (F f (.var 0) a))
def lower (f r:PR 2)(d:PR 1):L2.Form:=.all0 2 (.imp (Dom d (.var 2))
  (.imp (Below r (.var 2) (.var 1)) (avoid f (.var 2))))
def progress (f r:PR 2)(d:PR 1):L2.Form:=.all0 1 (.imp (Dom d (.var 1))
  (.imp (lower f r d) (avoid f (.var 1))))
def allAvoid (f:PR 2)(d:PR 1):L2.Form:=.all0 1 (.imp (Dom d (.var 1)) (avoid f (.var 1)))
def inductionAx (f r:PR 2)(d:PR 1):L2.Form:=.imp (progress f r d) (allAvoid f d)
def admitted (f:PR 2)(d:PR 1):L2.Form:=.all0 0 (graph (one d f) (v2 (.var 4) (.var 0)) (.num 1))
def descending (f r:PR 2):L2.Form:=.all0 0 (graph (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1))
def stop (f r:PR 2):L2.Form:=.ex0 0 (.neg (graph (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1)))

/-- The induction property is literally a universal negation of the
existing positive Σ1 graph syntax (which allows bounded quantifiers).
This supplies its syntactic Π1 representative with no appeal to an
uninterpreted PR function symbol. -/
theorem avoidPositiveSyntax (f:PR 2)(a:Term):
    ∃ q:PosForm, q.WellScoped ∧ avoid f a=.all0 0 (.neg (ofPA q.toForm)) := by
  let q:=compilePos f (v2 (.var 4) (.var 0)) a
  exact ⟨q,compilePos_scoped _ _ _,by simp [q,avoid,F,graph,compilePos_toForm]⟩

private theorem notFromBot (a:L2.Form)(h:D T (Γ++[a]) L2.Form.bot):D T Γ (.neg a):=by
  let H:=under T Γ
  exact H.mp (H.contrapos (introImp h)) (H.mp (H.dni _) (eqRefl .zero))

private theorem safeClosed (x:Nat)(t:Term)(h:t.vars=[])(A:L2.Form): SafeSubst0 x t A:=by
  induction A with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp _ _ ih jh=>exact ⟨ih,jh⟩
  | neg _ ih=>exact ih
  | all1 _ _ ih=>exact ih
  | all0 y _ ih=>
    by_cases e:y=x
    · exact Or.inl e
    · exact Or.inr ⟨by simp [h],ih⟩

private theorem Ffresh (f:PR 2)(n a:Term)(x:Nat)
    (h4:x≠4)(hn:x∉n.vars)(ha:x∉a.vars):x∉(F f n a).freeNumVars:=
  graphFreshNumber _ _ _ x
    (fun i=>Fin.cases (by simp [Term.vars,h4]) (fun j=>Fin.cases hn (fun z=>Fin.elim0 z) j) i) ha

private theorem domFresh (d:PR 1)(a:Term)(x:Nat)(h:x∉a.vars):x∉(Dom d a).freeNumVars:=
  graphFreshNumber _ _ _ x (fun _=>h) (by simp [Term.num,Term.vars])

private theorem belowFresh (r:PR 2)(a b:Term)(x:Nat)(h:x∉a.vars)(k:x∉b.vars):x∉(Below r a b).freeNumVars:=
  graphFreshNumber _ _ _ x (fun i=>Fin.cases h (fun j=>Fin.cases k (fun z=>Fin.elim0 z) j) i) (by simp [Term.num,Term.vars])

private theorem avoidFresh (f:PR 2)(a:Term)(x:Nat)(h4:x≠4)(ha:x∉a.vars):x∉(avoid f a).freeNumVars:=by
  by_cases h:x=0
  · subst x;simp [avoid,L2.Form.freeNumVars,List.mem_filter]
  · have fr:=Ffresh f (.var 0) a x h4 (by simp [Term.vars,h]) ha
    simp [avoid,L2.Form.freeNumVars,List.mem_filter,fr]

private theorem lowerFresh (f r:PR 2)(d:PR 1)(x:Nat)(h4:x≠4)(h1:x≠1):
    x∉(lower f r d).freeNumVars:=by
  by_cases h2:x=2
  · subst x;simp [lower,L2.Form.freeNumVars,List.mem_filter]
  · have a:=domFresh d (.var 2) x (by simp [Term.vars,h2])
    have b:=belowFresh r (.var 2) (.var 1) x (by simp [Term.vars,h2]) (by simp [Term.vars,h1])
    have c:=avoidFresh f (.var 2) x h4 (by simp [Term.vars,h2])
    simp [lower,L2.Form.freeNumVars,List.mem_filter,a,b,c]

private theorem progressFresh (f r:PR 2)(d:PR 1)(x:Nat)(h4:x≠4):
    x∉(progress f r d).freeNumVars:=by
  by_cases h1:x=1
  · subst x;simp [progress,L2.Form.freeNumVars,List.mem_filter]
  · have a:=domFresh d (.var 1) x (by simp [Term.vars,h1])
    have b:=lowerFresh f r d x h4 h1
    have c:=avoidFresh f (.var 1) x h4 (by simp [Term.vars,h1])
    simp [progress,L2.Form.freeNumVars,List.mem_filter,a,b,c]

private theorem allAvoidFresh (f:PR 2)(d:PR 1)(x:Nat)(h4:x≠4):
    x∉(allAvoid f d).freeNumVars:=by
  by_cases h1:x=1
  · subst x;simp [allAvoid,L2.Form.freeNumVars,List.mem_filter]
  · have a:=domFresh d (.var 1) x (by simp [Term.vars,h1])
    have b:=avoidFresh f (.var 1) x h4 (by simp [Term.vars,h1])
    simp [allAvoid,L2.Form.freeNumVars,List.mem_filter,a,b]

private theorem TIctrlFresh (f r:PR 2)(d:PR 1)(x:Nat)(h4:x≠4):
    x∉(inductionAx f r d).freeNumVars:=by
  simp [inductionAx,L2.Form.freeNumVars,progressFresh f r d x h4,allAvoidFresh f d x h4]

private theorem universalFresh (p:PR 2)(x:Nat)(h4:x≠4):
    x∉(L2.Form.all0 0 (graph p (v2 (.var 4) (.var 0)) (.num 1))).freeNumVars:=by
  by_cases h:x=0
  · subst x;simp [L2.Form.freeNumVars,List.mem_filter]
  · have fr:=graphFreshNumber p (v2 (.var 4) (.var 0)) (.num 1) x
      (fun i=>Fin.cases (by simp [Term.vars,h4]) (fun j=>Fin.cases (by simp [Term.vars,h]) (fun z=>Fin.elim0 z) j) i) (by simp [Term.num,Term.vars])
    simp [L2.Form.freeNumVars,List.mem_filter,fr]

private theorem universalAt (p:PR 2)(n:Term)
    (safe:SafeSubst0 0 n (graph p (v2 (.var 4) (.var 0)) (.num 1)))
    (h:D T Γ (.all0 0 (graph p (v2 (.var 4) (.var 0)) (.num 1)))) :
    D T Γ (graph p (v2 (.var 4) n) (.num 1)):=by
  have q:=graphSubstDerives (T:=T) (Γ:=Γ) p (v2 (.var 4) (.var 0)) (.num 1) 0 n safe
  have args : (fun i=>(v2 (Term.var 4) (Term.var 0) i).subst 0 n)=v2 (.var 4) n:=by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [args] at q
  exact q.mp (all0Elim h n safe)

private theorem admittedOutput (f:PR 2)(d:PR 1)(n a:Term)
    (h:D T Γ (graph (one d f) (v2 (.var 4) n) (.num 1)))
    (p:D T Γ (F f n a)):D T Γ (Dom d a):=
  (graphCompValues d (fun _=>f) (v2 (.var 4) n) (fun _=>a) (.num 1) (fun _=>p)).mp h

private theorem descendOutput (f r:PR 2)(a b:Term)
    (h:D T Γ (graph (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1)))
    (cur:D T Γ (F f (.var 0) a))(next:D T Γ (F f (.succ (.var 0)) b)):
    D T Γ (Below r b a):=by
  let ts:=v2 (Term.var 4) (Term.var 0)
  have g0:D T Γ (graph (.proj 0 : PR 2) ts (.var 4)):=eqRefl _
  have g1:D T Γ (graph (inc (.proj 1):PR 2) ts (.succ (.var 0))) := by
    apply graphCompIntro .succ (fun _=>.proj 1) ts (fun _=>.var 0) _ (fun _=>eqRefl _) (eqRefl _)
  have nxt:D T Γ (graph (nextProgram f) ts b):=by
    apply graphCompIntro f (Fin.cases (.proj 0) (fun _=>inc (.proj 1))) ts (v2 (.var 4) (.succ (.var 0))) b
    · intro i
      exact Fin.cases g0 (fun j=>Fin.cases g1 (fun z=>Fin.elim0 z) j) i
    · exact next
  let gs : Fin 2→PR 2 := Fin.cases (nextProgram f) (fun _=>f)
  have ds : ∀ i,D T Γ (graph (gs i) ts (v2 b a i)) := by
    intro i
    exact Fin.cases nxt (fun j=>Fin.cases cur (fun z=>Fin.elim0 z) j) i
  exact (graphCompValues r gs ts (v2 b a) (.num 1) ds).mp h

private theorem avoidContradicts (f:PR 2)(a n:Term)
    (d:D T Γ (avoid f a))(p:D T Γ (F f n a))
    (safe:SafeSubst0 0 n (F f (.var 0) a))(a0:0∉a.vars):
    D T Γ L2.Form.bot:=by
  have h:=all0Elim d n safe
  have q:=graphSubstDerives (T:=T) (Γ:=Γ) f (v2 (.var 4) (.var 0)) a 0 n safe
  have args:(fun i=>(v2 (Term.var 4) (Term.var 0) i).subst 0 n)=v2 (.var 4) n:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [args,term_subst_of_not_mem _ _ _ a0] at q
  exact mp (mp ((under T Γ).ex_falso _ _) h) (q.mpr p)

theorem literalProgress (f r:PR 2)(d:PR 1):
    D T [admitted f d,descending f r] (progress f r d):=by
  let Γ := [admitted f d,descending f r]
  apply gen0
  · apply introImp
    apply introImp
    let Δ := Γ++[Dom d (.var 1)]++[lower f r d]
    apply gen0
    · apply notFromBot
      let Ξ := Δ++[F f (.var 0) (.var 1)]
      have cur:D T Ξ (F f (.var 0) (.var 1)):=hyp (by simp [Ξ])
      have ex:D T Ξ (.ex0 2 (F f (.succ (.var 0)) (.var 2))) :=
        weaken (compileTotal f (v2 (.var 4) (.succ (.var 0))) 2 (by intro i;exact Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun z=>Fin.elim0 z) j) i)) (by simp)
      apply ex0Elim ex
      · let Ω := Ξ++[F f (.succ (.var 0)) (.var 2)]
        have next:D T Ω (F f (.succ (.var 0)) (.var 2)):=hyp (by simp [Ω])
        have a:D T Ω (admitted f d):=hyp (by simp [Ω,Ξ,Δ,Γ])
        have de:D T Ω (descending f r):=hyp (by simp [Ω,Ξ,Δ,Γ])
        have l:D T Ω (lower f r d):=hyp (by simp [Ω,Ξ,Δ])
        have dn:=admittedOutput f d _ _ (universalAt (one d f) (.succ (.var 0)) (safeNumSuccSelf _ _) a) next
        have e:=descendOutput f r _ _ (all0Self de) (weaken cur (by intro q h;exact List.mem_append_left _ h)) next
        have no:=mp (mp (all0Self l) dn) e
        exact avoidContradicts f (.var 2) (.succ (.var 0)) no next (safeNumSuccSelf _ _) (by decide)
      · intro q h
        rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · simp [Γ] at h
              rcases h with rfl|rfl
              · exact universalFresh (one d f) 2 (by decide)
              · exact universalFresh (descendProgram f r) 2 (by decide)
            · have e:q=Dom d (.var 1):=by simpa using h
              rw [e];exact domFresh _ _ _ (by decide)
          · have e:q=lower f r d:=by simpa using h
            rw [e];exact lowerFresh _ _ _ _ (by decide) (by decide)
        · have e:q=F f (.var 0) (.var 1):=by simpa using h
          rw [e];exact Ffresh _ _ _ _ (by decide) (by decide) (by decide)
      · decide
    · intro q h
      rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · simp at h
          rcases h with rfl|rfl
          · exact universalFresh (one d f) 0 (by decide)
          · exact universalFresh (descendProgram f r) 0 (by decide)
        · have e:q=Dom d (.var 1):=by simpa using h
          rw [e];exact domFresh _ _ _ (by decide)
      · have e:q=lower f r d:=by simpa using h
        rw [e];exact lowerFresh _ _ _ _ (by decide) (by decide)
  · intro q h
    simp at h
    rcases h with rfl|rfl
    · exact universalFresh (one d f) 1 (by decide)
    · exact universalFresh (descendProgram f r) 1 (by decide)

theorem literalStop (f r:PR 2)(d:PR 1):
    D T [] (.imp (admitted f d) (.imp (inductionAx f r d) (stop f r))):=by
  apply introImp
  apply introImp
  let Γ:=[admitted f d,inductionAx f r d]
  let Q:=L2.Form.all0 0 (.neg (.neg (graph (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1))))
  change D T Γ (.neg Q)
  apply notFromBot
  let Δ:=Γ++[Q]
  have fresh0:∀ q∈Δ,0∉q.freeNumVars:=by
    intro q h
    simp [Δ,Γ] at h
    rcases h with rfl|rfl|rfl
    · exact universalFresh (one d f) 0 (by decide)
    · exact TIctrlFresh _ _ _ _ (by decide)
    · simp [Q,L2.Form.freeNumVars,List.mem_filter]
  have de:D T Δ (descending f r):=gen0 (mp ((under T Δ).dne _) (all0Self (hyp (p:=Q) (by simp [Δ])))) fresh0
  have a:D T Δ (admitted f d):=hyp (by simp [Δ,Γ])
  have prImp:D T [] (.imp (admitted f d) (.imp (descending f r) (progress f r d))) :=
    introImp (Γ:=[]) (introImp (Γ:=[admitted f d]) (literalProgress (T:=T) f r d))
  have pr:D T Δ (progress f r d):=mp (mp (weaken prImp (by simp)) a) de
  have all:D T Δ (allAvoid f d):=mp (hyp (p:=inductionAx f r d) (by simp [Δ,Γ])) pr
  have ex:D T Δ (.ex0 1 (F f .zero (.var 1))):=
    weaken (compileTotal f (v2 (.var 4) .zero) 1 (by intro i;exact Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun z=>Fin.elim0 z) j) i)) (by simp)
  apply ex0Elim ex
  · let Ξ:=Δ++[F f .zero (.var 1)]
    have ext:∀ q∈Δ,q∈Ξ:=fun q h=>List.mem_append_left _ h
    have cur:D T Ξ (F f .zero (.var 1)):=hyp (by simp [Ξ])
    have da:=admittedOutput f d _ _ (universalAt (one d f) .zero (safeClosed _ _ rfl _) (weaken a ext)) cur
    have no:=mp (all0Self (weaken all ext)) da
    exact avoidContradicts f (.var 1) .zero no cur (safeClosed _ _ rfl _) (by decide)
  · intro q h
    simp [Δ,Γ] at h
    rcases h with rfl|rfl|rfl
    · exact universalFresh (one d f) 1 (by decide)
    · exact TIctrlFresh _ _ _ _ (by decide)
    · have e:=graphFreshNumber (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1) 1
          (fun i=>Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun z=>Fin.elim0 z) j) i) (by simp [Term.num,Term.vars])
      simp [Q,L2.Form.freeNumVars,List.mem_filter,e]
  · decide

def descAt (f r:PR 2):L2.Form:=graph (descendProgram f r) (v2 (.var 4) (.var 0)) (.num 1)

private theorem contradictionFromDescending (f r:PR 2)
    (h:D T Γ (stop f r))(de:D T Γ (descending f r))
    (fresh:∀ q∈Γ,0∉q.freeNumVars):D T Γ L2.Form.bot:=by
  have all:D T Γ (.all0 0 (.neg (.neg (descAt f r)))):=
    gen0 (mp ((under T Γ).dni _) (all0Self de)) fresh
  exact mp (mp ((under T Γ).ex_falso _ _) h) all

theorem literalConsistency (f r:PR 2)(d:PR 1)(bad:L2.Form)
    (stepProof : D T [] (.imp bad (descAt f r)))(freshBad:0∉bad.freeNumVars):
    D T [] (.imp (admitted f d) (.imp (inductionAx f r d) (.neg bad))):=by
  apply introImp
  apply introImp
  apply notFromBot
  let Γ:=[admitted f d,inductionAx f r d,bad]
  have a:D T Γ (admitted f d):=hyp (by simp [Γ])
  have ti:D T Γ (inductionAx f r d):=hyp (by simp [Γ])
  have h:D T Γ (stop f r):=mp (mp (weaken (literalStop (T:=T) f r d) (by simp)) a) ti
  have de:D T Γ (descending f r):=by
    apply gen0 (mp (weaken stepProof (by simp)) (hyp (by simp [Γ])))
    intro q hq
    simp [Γ] at hq
    rcases hq with rfl|rfl|rfl
    · exact universalFresh (one d f) 0 (by decide)
    · exact TIctrlFresh _ _ _ _ (by decide)
    · exact freshBad
  apply contradictionFromDescending f r h de
  intro q hq
  simp [Γ] at hq
  rcases hq with rfl|rfl|rfl
  · exact universalFresh (one d f) 0 (by decide)
  · exact TIctrlFresh _ _ _ _ (by decide)
  · exact freshBad

theorem literalWitness (f r:PR 2)(d:PR 1)(goal:L2.Form)
    (readout:D T [] (.imp (.neg (descAt f r)) goal))(freshGoal:0∉goal.freeNumVars):
    D T [] (.imp (admitted f d) (.imp (inductionAx f r d) goal)):=by
  apply introImp
  apply introImp
  let Γ:=[admitted f d,inductionAx f r d]
  apply mp ((under T Γ).dne goal)
  apply notFromBot
  let Δ:=Γ++[.neg goal]
  have a:D T Δ (admitted f d):=hyp (by simp [Δ,Γ])
  have ti:D T Δ (inductionAx f r d):=hyp (by simp [Δ,Γ])
  have h:D T Δ (stop f r):=mp (mp (weaken (literalStop (T:=T) f r d) (by simp)) a) ti
  have all:D T Δ (.all0 0 (.neg (.neg (descAt f r)))):=by
    have noGoal:D T Δ (.neg goal):=hyp (by simp [Δ])
    apply gen0 (mp ((under T Δ).contrapos (weaken readout (by simp))) noGoal)
    intro q hq
    simp [Δ,Γ] at hq
    rcases hq with rfl|rfl|rfl
    · exact universalFresh (one d f) 0 (by decide)
    · exact TIctrlFresh _ _ _ _ (by decide)
    · exact freshGoal
  exact mp (mp ((under T Δ).ex_falso _ _) h) all

#print axioms literalConsistency
#print axioms literalWitness
#print axioms avoidPositiveSyntax
#print axioms literalProgress
#print axioms literalStop
end L2Logic.ACA0.Context.PRStopping
