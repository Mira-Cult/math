import GradedClockArithmetic.CandidateLocal
import L2Logic.ArithmeticRelations

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Candidate
open Aperture.PRA Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def modelHolds (B:Nat→M→Prop):{n:Nat}→Relation n→(Fin n→M)→Prop
  | _,.check p,xs=>eval p xs=O
  | _,.mem X p,xs=>B X (eval p xs)
  | _,.imp p q,xs=>modelHolds B p xs→modelHolds B q xs
  | _,.neg p,xs=>¬modelHolds B p xs
  | _,.all p,xs=>∀ a,modelHolds B p (Fin.cases a xs)

def liftPR {n:Nat}(p:PR n):PR (n+1):=.comp p (fun i=>.proj i.succ)
def substitute {n m:Nat}(p:Relation n)(ts:Fin n→PR m):Relation m:=
  match p with
  | .check q=>.check (.comp q ts)
  | .mem X q=>.mem X (.comp q ts)
  | .imp q r=>.imp (substitute q ts) (substitute r ts)
  | .neg q=>.neg (substitute q ts)
  | .all q=>.all (substitute q (Fin.cases (.proj 0) (fun i=>liftPR (ts i))))

theorem liftPREval {n:Nat}(p:PR n)(xs:Fin n→M)(x:M):
  eval (liftPR p) (Fin.cases x xs)=eval p xs:=by
  rw [liftPR,Equations.comp]
  congr 1
  funext i
  rw [Equations.proj]
  rfl

theorem holdsSubstitute (B:Nat→M→Prop) {n m:Nat}(p:Relation n)(ts:Fin n→PR m)(xs:Fin m→M):
    modelHolds B (substitute p ts) xs↔modelHolds B p (fun i=>eval (ts i) xs):=by
  induction p generalizing m with
  | check p=>simp only [substitute,modelHolds,Equations.comp]
  | mem X p=>simp only [substitute,modelHolds,Equations.comp]
  | imp p q ih jh=>simp only [substitute,modelHolds,ih,jh]
  | neg p ih=>simp only [substitute,modelHolds,ih]
  | all p ih=>
    simp only [substitute,modelHolds,ih]
    apply forall_congr' fun a=>?_
    have eq:(fun i=>eval (Fin.cases (.proj 0) (fun j=>liftPR (ts j)) i) (Fin.cases a xs))=
        Fin.cases a (fun i=>eval (ts i) xs):=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [Fin.cases_zero,Equations.proj,Fin.cases_zero]
        rfl
      · simp only [Fin.cases_succ,liftPREval]
    rw [eq]

omit [Aperture.PRA.Model M] in
theorem modelAnd (B:Nat→M→Prop){n:Nat}(p q:Relation n)(xs:Fin n→M):
    modelHolds B (.and p q) xs↔modelHolds B p xs∧modelHolds B q xs:=by
  classical
  change (¬(modelHolds B p xs→¬modelHolds B q xs))↔_
  by_cases hp:modelHolds B p xs <;> by_cases hq:modelHolds B q xs <;> simp [hp,hq]

omit [Aperture.PRA.Model M] in
theorem modelEx (B:Nat→M→Prop){n:Nat}(p:Relation (n+1))(xs:Fin n→M):
    modelHolds B (.ex p) xs↔∃ x,modelHolds B p (Fin.cases x xs):=Classical.not_forall_not

def args2 {α:Type}(a b:α):Fin 2→α:=Fin.cases a (Fin.cases b Fin.elim0)
def args3 {α:Type}(a b c:α):Fin 3→α:=Fin.cases a (args2 b c)
def unary {n:Nat}(p:PR 1)(x:PR n):PR n:=.comp p (fun _=>x)
def binary {n:Nat}(p:PR 2)(x y:PR n):PR n:=.comp p (args2 x y)
def use1 {n:Nat}(p:Relation 1)(x:PR n):Relation n:=substitute p (fun _=>x)
def use2 {n:Nat}(p:Relation 2)(x y:PR n):Relation n:=substitute p (args2 x y)

theorem evalUnary {n:Nat}(p:PR 1)(x:PR n)(xs:Fin n→M):
  eval (unary p x) xs=at1 p (eval x xs):=by
  rw [unary,Equations.comp,at1]
  congr 1
  funext i
  have e:i=0:=Subsingleton.elim _ _
  subst i
  rfl
theorem evalBinary {n:Nat}(p:PR 2)(x y:PR n)(xs:Fin n→M):
  eval (binary p x y) xs=at2 p (eval x xs) (eval y xs):=by
  rw [binary,Equations.comp,at2]
  congr 1
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i

theorem modelUse1 (B:Nat→M→Prop){n:Nat}(p:Relation 1)(x:PR n)(xs:Fin n→M):
  modelHolds B (use1 p x) xs↔modelHolds B p (fun _=>eval x xs):=holdsSubstitute B p _ _
theorem modelUse2 (B:Nat→M→Prop){n:Nat}(p:Relation 2)(x y:PR n)(xs:Fin n→M):
  modelHolds B (use2 p x y) xs↔modelHolds B p (args2 (eval x xs) (eval y xs)):=by
  rw [use2,holdsSubstitute]
  have e : (fun i=>eval (args2 x y i) xs)=args2 (eval x xs) (eval y xs):=by
    funext i
    refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [e]

/-- Exactly the numerical symbols of the candidate proof; no semantic
predicate appears here outside the first-order relation syntax. -/
structure Signature where
  atom : Relation 2
  pool : Relation 2
  run : Relation 2
  endM : Relation 1
  gateM : Relation 2
  call : PR 2
  ask : PR 2
  build : PR 3
  loop : PR 3

def runAt (S:Signature){n:Nat}(x k:PR n):Relation n:=use2 S.run x k
def groundF (S:Signature){n:Nat}(u:PR n):Relation n:=
  .neg (.and (.neg (use1 S.endM u)) (.neg (.ex (.and (use2 S.gateM (liftPR u) (.proj 0))
    (.all (.all (runAt S (.proj 1) (.comp S.ask (args2 (.proj 2) (.proj 0))))))))))
def atomF (S:Signature){n:Nat}(f:PR n):Relation n:=
  .all (.imp (use2 S.atom (liftPR f) (.proj 0)) (groundF S (.proj 0)))
def goodF (S:Signature){n:Nat}(op:PR (n+1))(x:PR n)
    (A:Relation 1):Relation n:=
  .all (.imp (.all (.imp (use1 A (.proj 0)) (runAt S (.proj 0) (.proj 1))))
    (runAt S (liftPR x) op))
def safeF (S:Signature)(h:Nat):Relation 1:=
  match h with
  | 0=>atomF S (.proj 0)
  | h+1=>.and (atomF S (.proj 0))
    (.all (.imp (use1 (safeF S h) (.proj 0))
      (goodF S (.comp S.call (args2 (.proj 2) (.proj 0))) (.proj 0) (safeF S h))))
def poolF (S:Signature)(d:Nat){n:Nat}(l:PR n):Relation n:=
  .all (.imp (use2 S.pool (liftPR l) (.proj 0)) (use1 (safeF S d) (.proj 0)))
def buildsF (S:Signature)(d:Nat):Relation 1:=
  .all (.all (.imp (poolF S d (.proj 1))
    (goodF S (.comp S.build (args3 (.proj 3) (.proj 2) (.proj 0))) (.proj 0) (safeF S d))))
def loopsF (S:Signature)(d:Nat):Relation 1:=
  .all (.all (.imp (use1 (safeF S d) (.proj 1))
    (.imp (use1 (safeF S d) (.proj 0))
      (goodF S (.comp S.loop (args3 (.proj 3) (.proj 2) (.proj 0))) (.proj 0) (safeF S d)))))

theorem buildsArithmetic (S:Signature)(d:Nat)(xs:Fin 1→PALogic.Spec.PA.Term):
  L2Logic.L2.IsArith ((buildsF S d).compile xs):=compile_arith _ _
theorem loopsArithmetic (S:Signature)(d:Nat)(xs:Fin 1→PALogic.Spec.PA.Term):
  L2Logic.L2.IsArith ((loopsF S d).compile xs):=compile_arith _ _


structure Matches (S:Signature)(o:Candidate.Ops M)(B:Nat→M→Prop) : Prop where
  atom : ∀ f u,modelHolds B S.atom (args2 f u)↔o.atom f u
  pool : ∀ l y,modelHolds B S.pool (args2 l y)↔o.pool l y
  run : ∀ x k,modelHolds B S.run (args2 x k)↔o.run x k
  endM : ∀ u,modelHolds B S.endM (fun _=>u)↔o.endM u
  gateM : ∀ u f,modelHolds B S.gateM (args2 u f)↔o.gateM u f
  call : ∀ f k,eval S.call (args2 f k)=o.push (.call f) k
  ask : ∀ f k,eval S.ask (args2 f k)=o.push (.ask f) k
  build : ∀ n l k,eval S.build (args3 n l k)=o.push (.build n l) k
  loop : ∀ n f k,eval S.loop (args3 n f k)=o.push (.loop n f) k

variable {S:Signature}{o:Candidate.Ops M}{B:Nat→M→Prop}
theorem runExact (H:Matches S o B){n:Nat}(x k:PR n)(xs:Fin n→M):
    modelHolds B (runAt S x k) xs↔o.run (eval x xs) (eval k xs):=by
  rw [runAt,modelUse2,H.run]
omit [Aperture.PRA.Model M] in
theorem evalVector2 {n:Nat}(p q:PR n)(xs:Fin n→M):
    (fun i=>eval (args2 p q i) xs)=args2 (eval p xs) (eval q xs):=by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
omit [Aperture.PRA.Model M] in
theorem evalVector3 {n:Nat}(p q r:PR n)(xs:Fin n→M):
    (fun i=>eval (args3 p q r i) xs)=args3 (eval p xs) (eval q xs) (eval r xs):=by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) j) i

set_option linter.unusedSimpArgs false in
theorem groundExact (H:Matches S o B){n:Nat}(u:PR n)(xs:Fin n→M):
    modelHolds B (groundF S u) xs↔Ground o (eval u xs):=by
  classical
  unfold groundF Ground
  simp only [modelHolds,modelAnd,modelEx,modelUse1,modelUse2,H.endM,H.gateM,
    runExact H,liftPREval,Equations.comp,evalVector2,Equations.proj,H.ask,Done,Fin.cases_zero,Fin.cases_succ]
  change (¬(¬ o.endM (eval u xs) ∧ ¬∃ f,o.gateM (eval u xs) f ∧
    ∀ x k,o.run x (o.push (.ask f) k)))↔_
  by_cases h₁:o.endM (eval u xs) <;>
    by_cases h₂:∃ f,o.gateM (eval u xs) f ∧ ∀ x k,o.run x (o.push (.ask f) k) <;> simp [h₁,h₂]

set_option linter.unusedSimpArgs false in
theorem atomExact (H:Matches S o B){n:Nat}(f:PR n)(xs:Fin n→M):
    modelHolds B (atomF S f) xs↔Atoms o (eval f xs):=by
  unfold atomF Atoms
  simp only [modelHolds,modelUse2,H.atom,groundExact H,liftPREval,Equations.proj,Fin.cases_zero]

-- The actual continuation equation is independent of the encoding of its instruction.
theorem goodFExact (H:Matches S o B){n:Nat}(p:PR (n+1))(x:PR n)(A:Relation 1)
    (xs:Fin n→M) :
    modelHolds B (goodF S p x A) xs↔∀ k,
      (∀ y,modelHolds B A (fun _=>y)→o.run y k)→
        o.run (eval x xs) (eval p (Fin.cases k xs)):=by
  unfold goodF
  simp only [modelHolds,modelUse1,runExact H,liftPREval,Equations.proj,Fin.cases_zero]
  rfl

set_option linter.unusedSimpArgs false in
theorem safeExact (H:Matches S o B)(h:Nat)(f:M):
    modelHolds B (safeF S h) (fun _=>f)↔Safe o h f:=by
  induction h generalizing f with
  | zero=>
    rw [safeF,Safe,atomExact H,Equations.proj]
  | succ h ih=>
    rw [safeF,Safe,modelAnd,atomExact H,Equations.proj]
    apply and_congr_right
    intro _
    simp only [modelHolds,modelUse1,goodFExact H,Equations.proj,Fin.cases_zero,Fin.cases_succ,Equations.comp,
      evalVector2,H.call,Done,Good,ih]
    rfl

set_option linter.unusedSimpArgs false in
theorem poolExact (H:Matches S o B)(d:Nat){n:Nat}(l:PR n)(xs:Fin n→M):
    modelHolds B (poolF S d l) xs↔Pool o d (eval l xs):=by
  unfold poolF Pool
  simp only [modelHolds,modelUse2,H.pool,liftPREval,Equations.proj,Fin.cases_zero,modelUse1,safeExact H]

set_option linter.unusedSimpArgs false in
theorem buildsExact (H:Matches S o B)(d:Nat)(n:M):
    modelHolds B (buildsF S d) (fun _=>n)↔Builds o d n:=by
  unfold buildsF Builds
  simp only [modelHolds,poolExact H,goodFExact H,safeExact H,Equations.proj,Fin.cases_zero,
    Fin.cases_succ,Equations.comp,evalVector3,H.build,Good,Done]
  rfl
set_option linter.unusedSimpArgs false in
theorem loopsExact (H:Matches S o B)(d:Nat)(n:M):
    modelHolds B (loopsF S d) (fun _=>n)↔Loops o d n:=by
  unfold loopsF Loops
  simp only [modelHolds,modelUse1,goodFExact H,safeExact H,Equations.proj,Fin.cases_zero,
    Fin.cases_succ,Equations.comp,evalVector3,H.loop,Good,Done]
  rfl

/-- The induction premise is ordinary model truth of the actual finite
arithmetic formula language, not an induction over all subsets of the model. -/
def ArithmeticInduction (B:Nat→M→Prop):Prop:=
  ∀ r:Relation 1,modelHolds B r (fun _=>Z)→
    (∀ n,modelHolds B r (fun _=>n)→modelHolds B r (fun _=>Aperture.PRA.S n))→
      ∀ n,modelHolds B r (fun _=>n)

theorem fromArithmeticInduction (H:Matches S o B)(hz:o.zero=Z)(hs:∀ n,o.succ n=Aperture.PRA.S n)
    (I:ArithmeticInduction B)(d:Nat):Inductions o d:=by
  constructor
  · intro p q n
    apply (buildsExact H d n).mp
    apply I (buildsF S d)
    · apply (buildsExact H d Z).mpr; rwa [←hz]
    · intro x hx
      apply (buildsExact H d _).mpr
      rw [←hs]
      exact q x ((buildsExact H d x).mp hx)
  · intro p q n
    apply (loopsExact H d n).mp
    apply I (loopsF S d)
    · apply (loopsExact H d Z).mpr; rwa [←hz]
    · intro x hx
      apply (loopsExact H d _).mpr
      rw [←hs]
      exact q x ((loopsExact H d x).mp hx)

#print axioms safeExact
#print axioms buildsExact
#print axioms loopsExact
#print axioms fromArithmeticInduction
#print axioms holdsSubstitute
#print axioms buildsArithmetic
#print axioms loopsArithmetic
end Aperture.Graded.ArrowFloor.Candidate
