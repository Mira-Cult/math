import OrdinalAnalysisAdaptersGroundReaderFunctional436.NamedTerms
/-! Effective bounded-formula front end into the actual ground relative
PR syntax. Numerical bounded universals are finite accumulator loops,
not host-language quantifiers or termination assertions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Aperture.Code
open Ground.Small.Op
open L2Logic.L2
open PALogic.Spec.PA (Env)
abbrev SForm := Form

def eqCode (a b : RTerm) : RTerm :=
  app₂ (.embed (eqIf (.proj 0) (.proj 1) .zero (inc .zero))) a b
def ltCode (a b : RTerm) : RTerm :=
  app₂ (.embed (ltIf (.proj 0) (.proj 1) .zero (inc .zero))) a b
def impCode (a b : RTerm) : RTerm := pick a b .zero
def negCode (a : RTerm) : RTerm := pick a one .zero

theorem eqCodeExact (a b : RTerm) (f : Oracle) (e : Nat) :
    val (eqCode a b) f e=0 ↔ val a f e=val b f e := by
  unfold eqCode val
  rw [evApp₂,run,RPR.embed_eval,runEq]
  change (if a.eval f (cons e Fin.elim0)=b.eval f (cons e Fin.elim0) then 0 else 1)=0 ↔ _
  split <;> simp_all

theorem ltCodeExact (a b : RTerm) (f : Oracle) (e : Nat) :
    val (ltCode a b) f e=0 ↔ val a f e<val b f e := by
  unfold ltCode val
  rw [evApp₂,run,RPR.embed_eval,runLt]
  change (if a.eval f (cons e Fin.elim0)<b.eval f (cons e Fin.elim0) then 0 else 1)=0 ↔ _
  split <;> simp_all

theorem impCodeExact (a b : RTerm) (f : Oracle) (e : Nat) :
    val (impCode a b) f e=0 ↔ (val a f e=0 → val b f e=0) := by
  unfold impCode val
  rw [evPick]
  split <;> simp_all [RPR.eval]

theorem negCodeExact (a : RTerm) (f : Oracle) (e : Nat) :
    val (negCode a) f e=0 ↔ ¬ val a f e=0 := by
  unfold negCode val
  rw [evPick]
  split <;> simp_all [Ground.Small.Op.one,app,RPR.eval,cons,Fin.cases_zero,Fin.cases_succ]

def allStep (body : RTerm) : RPR 3 :=
  pick (.proj 0) (app body (pair (.proj 1) (.proj 2))) one

def allCount (body : RTerm) : Ground.Small.Block := .recN .zero (allStep body)
def allBelow (bound body : RTerm) : RTerm :=
  app₂ (allCount body) bound (.proj 0)

theorem allStepEval (body : RTerm) (f : Oracle) (acc i e : Nat) :
    (allStep body).eval f (cons acc (cons i (cons e Fin.elim0))) =
      if acc=0 then val body f (encode i e) else 1 := by
  rw [allStep,evPick,evApp,evPair]
  rfl

theorem allCountExact (body : RTerm) (f : Oracle) (n e : Nat) :
    run (allCount body) f n e=0 ↔ ∀ i<n,val body f (encode i e)=0 := by
  induction n with
  | zero=>change (0=0 ↔ ∀ i<0,val body f (encode i e)=0); simp
  | succ n ih=>
    change (allStep body).eval f (cons (run (allCount body) f n e)
      (cons n (cons e Fin.elim0)))=0 ↔ _
    rw [allStepEval]
    by_cases h : run (allCount body) f n e=0
    · simp only [h,ite_true]
      constructor
      · intro new i hi
        by_cases ei : i=n
        · subst i; exact new
        · exact ih.mp h i (by omega)
      · intro all; exact all n (by omega)
    · simp only [h,ite_false]
      constructor
      · intro z; omega
      · intro all
        exact False.elim (h (ih.mpr (fun i hi=>all i (by omega))))

theorem allBelowExact (bound body : RTerm) (f : Oracle) (e : Nat) :
    val (allBelow bound body) f e=0 ↔
      ∀ i<val bound f e,val body f (encode i e)=0 := by
  unfold allBelow val
  rw [evApp₂,allCountExact]
  rfl

def boundedCode (Γ : List Nat) : SForm→Option RTerm
  | .eq t u=>some (eqCode (termCode Γ t) (termCode Γ u))
  | .lt t u=>some (ltCode (termCode Γ t) (termCode Γ u))
  | .mem t X=>some (memCode X (termCode Γ t))
  | .imp p q=>do
    let a ← boundedCode Γ p
    let b ← boundedCode Γ q
    pure (impCode a b)
  | .neg p=>(boundedCode Γ p).map negCode
  | .all0 x (.imp (.lt (.var y) t) p)=>
    if x=y ∧ x∉t.vars then
      (boundedCode (x::Γ) p).map (allBelow (termCode Γ t))
    else none
  | _=>none

theorem boundedCodeExact (Γ : List Nat) (p : SForm) :
    (boundedCode Γ p).isSome=true ↔ L2Logic.RCA0.Bounded p := by
  fun_induction boundedCode Γ p <;> simp_all [L2Logic.RCA0.Bounded,Option.isSome_map]
  case case4 =>
    rename_i Γ p q ihp ihq
    cases ep : boundedCode Γ p <;> cases eq : boundedCode Γ q <;> simp_all
  case case6 =>
    rename_i Γ x y t p h ih
    obtain ⟨e,b⟩:=h
    subst x
    exact fun _=>b

theorem boundedCodeSound (Γ : List Nat) (p : SForm) (c : RTerm)
    (h : boundedCode Γ p=some c) (f : Oracle) (e : Nat) :
    val c f e=0 ↔ p.holds (packedEnv Γ e) (oracleSets f) := by
  fun_induction boundedCode Γ p generalizing c e <;>
    simp_all [Form.holds,eqCodeExact,ltCodeExact,memCodeExact,impCodeExact,negCodeExact,
      termCodeExact,allBelowExact,packedExtend]
  case case1=>subst c; simp [eqCodeExact,termCodeExact]
  case case2=>subst c; simp [ltCodeExact,termCodeExact]
  case case3=>subst c; simp [memCodeExact,termCodeExact]
  case case4 =>
    rename_i Γ p q ihp ihq
    cases ep : boundedCode Γ p <;> cases eq : boundedCode Γ q <;> simp_all
    subst c
    rw [impCodeExact]
    simp_all
  case case5 =>
    rename_i Γ p ih
    obtain ⟨a,ha,rfl⟩:=h
    rw [negCodeExact,ih a ha e]
  case case6 =>
    rename_i Γ x y t p guard ih
    obtain ⟨eq,nb⟩:=guard
    subst x
    obtain ⟨a,ha,rfl⟩:=h
    rw [allBelowExact,termCodeExact]
    simp only [PALogic.Spec.PA.Term.eval,Env.update,ite_true,
      PALogic.PATrace.eval_update_of_not_mem _ _ _ _ nb]
    exact forall_congr' fun i=>imp_congr_right fun _=>by
      rw [ih a ha,packedExtend]

#print axioms boundedCodeExact
#print axioms boundedCodeSound
end Ground.RelativeFrontend
