import LeanToPRA.NatProof
import PRALogic.TwoHistory
import PRALogic.FiniteWindow
set_option autoImplicit false
namespace LeanToPRA.PRDefinition
open Aperture.PRA Aperture.Bridge Aperture.Code
open Lean Meta Elab Command Term

/-- A piece of compiled standard arithmetic, with its independently
computed host meaning and actual PR evaluation correctness. -/
structure StandardProgram (n : Nat) where
  program : PR n
  meaning : (Fin n→Nat)→Nat
  correct : ∀ v,program.eval v=meaning v

def StandardProgram.projection {n : Nat} (i : Fin n) : StandardProgram n :=
  ⟨.proj i,fun v=>v i,fun _=>rfl⟩
def StandardProgram.literal (n k : Nat) : StandardProgram n :=
  ⟨constant k,fun _=>k,runConstant k⟩

def StandardProgram.applyOperation {n m : Nat} {host : (Fin m→Nat)→Nat}
    (d : ModelOperation naturalRepresentation m host)
    (ps : Fin m→StandardProgram n) : StandardProgram n where
  program:=.comp d.program (fun i=>(ps i).program)
  meaning:=fun v=>host (fun i=>(ps i).meaning v)
  correct:=by
    intro v
    change d.program.eval (fun i=>(ps i).program.eval v)=host (fun i=>(ps i).meaning v)
    have e : (fun i=>(ps i).program.eval v)=(fun i=>(ps i).meaning v) :=
      funext fun i=>(ps i).correct v
    rw [e]
    let w:=fun i=>(ps i).meaning v
    have c:=d.exactStandard w
    have q:=d.exactProgram Nat w
    change d.read Nat w=host w at c
    change d.read Nat w=d.program.eval w at q
    exact q.symm.trans c

/-- Literal model readback of a composed registered operation. -/
theorem StandardProgram.applyOperationRead {n m:Nat}{host:(Fin m→Nat)→Nat}
    (d:ModelOperation naturalRepresentation m host)(ps:Fin m→StandardProgram n)
    {M:Type}[Ops M][Model M] (v:Fin n→M):
    eval (StandardProgram.applyOperation d ps).program v=d.read M (fun i=>eval (ps i).program v):=by
  change eval (.comp d.program (fun i=>(ps i).program)) v=_
  rw [Equations.comp,d.exactProgram]

theorem StandardProgram.recEval {n : Nat} (b : StandardProgram n)
    (s : StandardProgram (n+2)) (v : Fin n→Nat) (k : Nat) :
    (PR.recN b.program s.program).eval (push k v)=
    Nat.rec (b.meaning v) (fun i acc=>s.meaning (push acc (push i v))) k := by
  change Nat.rec (motive:=fun _=>Nat) (b.program.eval v)
    (fun i acc=>s.program.eval (push acc (push i v))) k=_
  induction k with
  | zero=>exact b.correct v
  | succ k ih=>
    change s.program.eval (push (Nat.rec (motive:=fun _=>Nat) (b.program.eval v)
      (fun i acc=>s.program.eval (push acc (push i v))) k) (push k v)) =
      s.meaning (push (Nat.rec (motive:=fun _=>Nat) (b.meaning v)
      (fun i acc=>s.meaning (push acc (push i v))) k) (push k v))
    rw [ih,s.correct]

/-- Capture only the parameters actually used by the recursive body.
Unneeded arguments must not be retained in the recursive state: doing so
would prevent literal computation-rule comparison of successive calls. -/
def StandardProgram.recursion {n k : Nat} (b : StandardProgram k)
    (s : StandardProgram (k+2)) (major : StandardProgram n)
    (captures : Fin k→StandardProgram n) : StandardProgram n where
  program:=.comp (.recN b.program s.program)
    (push major.program (fun i=>(captures i).program))
  meaning:=fun v=>
    let w:=fun i=>(captures i).meaning v
    Nat.rec (b.meaning w) (fun i acc=>s.meaning (push acc (push i w))) (major.meaning v)
  correct:=by
    intro v
    change (PR.recN b.program s.program).eval
      (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=_
    have e : (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=
        push (major.meaning v) (fun i=>(captures i).meaning v) := by
      funext i
      exact Fin.cases (major.correct v) (fun j=>(captures j).correct v) i
    rw [e,StandardProgram.recEval]

/-- The decoded state contains consecutive values. The recursive step
has inputs newer value, older value, predecessor index, then captures. -/
def twoMeaning {k : Nat} (b0 b1 : StandardProgram k) (s : StandardProgram (k+3))
    (v : Fin k→Nat) (n : Nat) : Nat × Nat :=
  Nat.rec (b0.meaning v,b1.meaning v)
    (fun i state=>(state.2,s.meaning (push state.2 (push state.1 (push i v))))) n

theorem StandardProgram.twoEval {k : Nat} (b0 b1 : StandardProgram k)
    (s : StandardProgram (k+3)) (v : Fin k→Nat) (n : Nat) :
    ((TwoHistory.output b0.program b1.program s.program).eval (push n v),
      (TwoHistory.output b0.program b1.program s.program).eval (push n.succ v))=
      twoMeaning b0 b1 s v n := by
  induction n with
  | zero =>
    change (eval (TwoHistory.output b0.program b1.program s.program) (push Z v),
      eval (TwoHistory.output b0.program b1.program s.program) (push (S Z) v))=_
    rw [TwoHistory.outputZero,TwoHistory.outputOne]
    change (b0.program.eval v,b1.program.eval v)=(b0.meaning v,b1.meaning v)
    rw [b0.correct,b1.correct]
  | succ n ih =>
    have a:=congrArg Prod.fst ih
    have b:=congrArg Prod.snd ih
    change (TwoHistory.output b0.program b1.program s.program).eval (push n v)=(twoMeaning b0 b1 s v n).1 at a
    change (TwoHistory.output b0.program b1.program s.program).eval (push n.succ v)=(twoMeaning b0 b1 s v n).2 at b
    change ((TwoHistory.output b0.program b1.program s.program).eval (push n.succ v),
      eval (TwoHistory.output b0.program b1.program s.program) (push (S (S n)) v))=_
    rw [TwoHistory.outputStep]
    change ((TwoHistory.output b0.program b1.program s.program).eval (push n.succ v),
      s.program.eval (push ((TwoHistory.output b0.program b1.program s.program).eval (push n.succ v))
        (push ((TwoHistory.output b0.program b1.program s.program).eval (push n v)) (push n v))))=_
    rw [a,b,s.correct]
    rfl

def StandardProgram.twoRecursion {n k : Nat} (b0 b1 : StandardProgram k)
    (s : StandardProgram (k+3)) (major : StandardProgram n)
    (captures : Fin k→StandardProgram n) : StandardProgram n where
  program:=.comp (TwoHistory.output b0.program b1.program s.program)
    (push major.program (fun i=>(captures i).program))
  meaning:=fun v=>(twoMeaning b0 b1 s (fun i=>(captures i).meaning v) (major.meaning v)).1
  correct:=by
    intro v
    change (TwoHistory.output b0.program b1.program s.program).eval
      (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=_
    have e : (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=
        push (major.meaning v) (fun i=>(captures i).meaning v) := by
      funext i
      exact Fin.cases (major.correct v) (fun j=>(captures j).correct v) i
    rw [e]
    exact congrArg Prod.fst (StandardProgram.twoEval b0 b1 s _ _)

/-- Host semantics of the decoded newest-first finite-window state. -/
def windowMeaning {w k:Nat} (b:Fin (w+1)→StandardProgram k)
    (s:StandardProgram ((w+1)+(k+1))) (v:Fin k→Nat) (n:Nat):Fin (w+1)→Nat :=
  Nat.rec (motive:=fun _=>Fin (w+1)→Nat) (fun j=>(b j).meaning v)
    (fun i r=>push (s.meaning (FiniteWindow.args r i v)) (fun j=>r j.castSucc)) n

theorem StandardProgram.windowEval {w k:Nat} (b:Fin (w+1)→StandardProgram k)
    (s:StandardProgram ((w+1)+(k+1))) (v:Fin k→Nat) (n:Nat):
    FiniteWindow.values (M:=Nat) (fun j=>(b j).program) s.program n v=windowMeaning b s v n:=by
  induction n with
  | zero =>
    change FiniteWindow.values (M:=Nat) (fun j=>(b j).program) s.program Z v=_
    rw [FiniteWindow.valuesZero]
    funext j
    exact (b j).correct v
  | succ n ih =>
    change FiniteWindow.values (M:=Nat) (fun j=>(b j).program) s.program (S n) v=_
    rw [FiniteWindow.valuesSucc,ih]
    change push (s.program.eval (FiniteWindow.args (windowMeaning b s v n) n v)) _=_
    rw [s.correct]
    rfl

def StandardProgram.windowRecursion {w n k:Nat} (b:Fin (w+1)→StandardProgram k)
    (s:StandardProgram ((w+1)+(k+1))) (major:StandardProgram n)
    (captures:Fin k→StandardProgram n):StandardProgram n where
  program:=.comp (FiniteWindow.output (fun j=>(b j).program) s.program)
    (push major.program (fun i=>(captures i).program))
  meaning:=fun v=>windowMeaning b s (fun i=>(captures i).meaning v) (major.meaning v) (Fin.last w)
  correct:=by
    intro v
    change (FiniteWindow.output (fun j=>(b j).program) s.program).eval
      (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=_
    have e : (fun i=>(push major.program (fun j=>(captures j).program) i).eval v)=
        push (major.meaning v) (fun i=>(captures i).meaning v) := by
      funext i
      exact Fin.cases (major.correct v) (fun j=>(captures j).correct v) i
    rw [e]
    change eval (FiniteWindow.output (fun j=>(b j).program) s.program) (push (major.meaning v) (fun i=>(captures i).meaning v))=_
    rw [FiniteWindow.outputRead,StandardProgram.windowEval]

/-- Exact first-order comparison choices compile to existing primitive
recursive arithmetic instructions, not a Boolean oracle. -/
def StandardProgram.ifEq {n : Nat} (x y a b : StandardProgram n) : StandardProgram n where
  program:=eqIf x.program y.program a.program b.program
  meaning:=fun v=>if x.meaning v=y.meaning v then a.meaning v else b.meaning v
  correct:=by intro v; rw [runEq,x.correct,y.correct,a.correct,b.correct]

def StandardProgram.ifLt {n : Nat} (x y a b : StandardProgram n) : StandardProgram n where
  program:=ltIf x.program y.program a.program b.program
  meaning:=fun v=>if x.meaning v<y.meaning v then a.meaning v else b.meaning v
  correct:=by intro v; rw [runLt,x.correct,y.correct,a.correct,b.correct]

def StandardProgram.ifLe {n : Nat} (x y a b : StandardProgram n) : StandardProgram n where
  program:=ltIf y.program x.program b.program a.program
  meaning:=fun v=>if x.meaning v≤y.meaning v then a.meaning v else b.meaning v
  correct:=by
    intro v
    rw [runLt,y.correct,x.correct,b.correct,a.correct]
    split <;> split <;> omega

/-- The equation compiler's course-of-values recursor reduces to ordinary
primitive recursion when its step inspects only the immediately previous
value. The tail-independence obligation is a real Lean proof. -/
theorem immediateBrec (F : (n : Nat) → Nat.below (motive:=fun _=>Nat) n → Nat)
    (b : Nat) (s : Nat→Nat→Nat)
    (h0 : F 0 PUnit.unit=b)
    (hS : ∀ n a (t : Nat.below (motive:=fun _=>Nat) n),F n.succ ⟨a,t⟩=s n a)
    (n : Nat) : Nat.brecOn (motive:=fun _=>Nat) n F=Nat.rec (motive:=fun _=>Nat) b s n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    change F n.succ (Nat.brecOn.go (motive:=fun _=>Nat) n F)=s n (Nat.rec (motive:=fun _=>Nat) b s n)
    rw [←ih]
    exact hS n _ _

/-- Exact tail-independent two-predecessor reduction. Both initial
values and the step's independence of every earlier result are checked
by ordinary Lean proof, not assumed from inspection. -/
theorem twoBrec (F : (n : Nat) → Nat.below (motive:=fun _=>Nat) n → Nat)
    (b0 b1 : Nat) (s : Nat→Nat→Nat→Nat)
    (h0 : F 0 PUnit.unit=b0)
    (h1 : ∀ a : Nat, F 1 ⟨a,PUnit.unit⟩=b1)
    (hS : ∀ n a b (t : Nat.below (motive:=fun _=>Nat) n),
      F n.succ.succ ⟨a,⟨b,t⟩⟩=s n a b)
    (n : Nat) : Nat.brecOn (motive:=fun _=>Nat) n F=
      (Nat.rec (motive:=fun _=>Nat × Nat) (b0,b1) (fun i p=>(p.2,s i p.2 p.1)) n).1 := by
  have hpair (n : Nat) :
      (Nat.brecOn (motive:=fun _=>Nat) n F,Nat.brecOn (motive:=fun _=>Nat) n.succ F)=
        Nat.rec (motive:=fun _=>Nat × Nat) (b0,b1) (fun i p=>(p.2,s i p.2 p.1)) n := by
    induction n with
    | zero =>
      change (F 0 PUnit.unit,F 1 ⟨F 0 PUnit.unit,PUnit.unit⟩)=(b0,b1)
      rw [h0,h1]
    | succ n ih =>
      have a:=congrArg Prod.fst ih
      have b:=congrArg Prod.snd ih
      have st:Nat.brecOn (motive:=fun _=>Nat) n.succ.succ F=
        s n (Nat.brecOn (motive:=fun _=>Nat) n.succ F) (Nat.brecOn (motive:=fun _=>Nat) n F):=by
        exact hS n _ _ _
      change (Nat.brecOn (motive:=fun _=>Nat) n.succ F,Nat.brecOn (motive:=fun _=>Nat) n.succ.succ F)=_
      rw [st]
      change Nat.brecOn (motive:=fun _=>Nat) n F=(Nat.rec (motive:=fun _=>Nat × Nat) (b0,b1) (fun i p=>(p.2,s i p.2 p.1)) n).1 at a
      change Nat.brecOn (motive:=fun _=>Nat) n.succ F=(Nat.rec (motive:=fun _=>Nat × Nat) (b0,b1) (fun i p=>(p.2,s i p.2 p.1)) n).2 at b
      rw [a,b]
  exact congrArg Prod.fst (hpair n)

/-- Program-indexed version avoids higher-order unification of the
step body at projections of the paired host state. -/
theorem twoBrecProgram {k : Nat} (F : (n : Nat) → Nat.below (motive:=fun _=>Nat) n → Nat)
    (b0 b1 : StandardProgram k) (s : StandardProgram (k+3)) (v : Fin k→Nat)
    (h0 : F 0 PUnit.unit=b0.meaning v)
    (h1 : ∀ a : Nat, F 1 ⟨a,PUnit.unit⟩=b1.meaning v)
    (hS : ∀ n a b (t : Nat.below (motive:=fun _=>Nat) n),
      F n.succ.succ ⟨a,⟨b,t⟩⟩=s.meaning (push a (push b (push n v))))
    (n : Nat) : Nat.brecOn (motive:=fun _=>Nat) n F=(twoMeaning b0 b1 s v n).1 :=
  twoBrec F (b0.meaning v) (b1.meaning v) (fun i a b=>s.meaning (push a (push b (push i v)))) h0 h1 hS n

/-- Reconstruct exactly a finite newest-first prefix of the dependent
`Nat.below` value, retaining the older tail as an opaque parameter. -/
def belowPrefix : (w n:Nat)→(Fin w→Nat)→Nat.below (motive:=fun _=>Nat) n→
    Nat.below (motive:=fun _=>Nat) (n+w)
  | 0,_,_,t=>t
  | w+1,n,r,t=>⟨r 0,belowPrefix w n (fun j=>r j.succ) t⟩

noncomputable def belowState (F:(n:Nat)→Nat.below (motive:=fun _=>Nat) n→Nat):
    (n:Nat)→Nat.below (motive:=fun _=>Nat) n
  | 0=>PUnit.unit
  | n+1=>Nat.brecOn.go (motive:=fun _=>Nat) n F

theorem belowStateSucc (F:(n:Nat)→Nat.below (motive:=fun _=>Nat) n→Nat)(n:Nat):
    belowState F n.succ=⟨Nat.brecOn (motive:=fun _=>Nat) n F,belowState F n⟩:=by
  cases n <;> rfl

theorem brecState (F:(n:Nat)→Nat.below (motive:=fun _=>Nat) n→Nat)(n:Nat):
    Nat.brecOn (motive:=fun _=>Nat) n F=F n (belowState F n):=by
  cases n <;> rfl

theorem belowStatePrefix (F:(n:Nat)→Nat.below (motive:=fun _=>Nat) n→Nat)
    (w n:Nat):
    belowState F (n+w)=belowPrefix w n
      (fun j=>Nat.brecOn (motive:=fun _=>Nat) (n+(w-1-j.val)) F) (belowState F n):=by
  induction w with
  | zero=>rfl
  | succ w ih=>
    change belowState F (n+w).succ=_
    rw [belowStateSucc,belowPrefix,ih]
    congr 1
    congr 1
    funext j
    congr 1
    simp only [Fin.val_succ]
    omega

/-- A bounded window source proof uses only the literal initial values
and a step independent of all entries outside this finite prefix.
The theorem is uniform in the external width and captured environment. -/
theorem windowBrecProgram {w k:Nat} (F:(n:Nat)→Nat.below (motive:=fun _=>Nat) n→Nat)
    (b:Fin (w+1)→StandardProgram k)(s:StandardProgram ((w+1)+(k+1)))(v:Fin k→Nat)
    (h0:∀ j:Fin (w+1),Nat.brecOn (motive:=fun _=>Nat) (w-j.val) F=(b j).meaning v)
    (hS:∀ n (r:Fin (w+1)→Nat) (t:Nat.below (motive:=fun _=>Nat) n),
      F (n+(w+1)) (belowPrefix (w+1) n r t)=s.meaning (FiniteWindow.args r n v))
    (n:Nat):Nat.brecOn (motive:=fun _=>Nat) n F=windowMeaning b s v n (Fin.last w):=by
  have eq (n:Nat):windowMeaning b s v n=fun j=>Nat.brecOn (motive:=fun _=>Nat) (n+(w-j.val)) F:=by
    induction n with
    | zero=>
      funext j
      change (b j).meaning v=Nat.brecOn (motive:=fun _=>Nat) (0+(w-j.val)) F
      rw [Nat.zero_add]
      exact (h0 j).symm
    | succ n ih=>
      funext j
      change push (s.meaning (FiniteWindow.args (windowMeaning b s v n) n v))
        (fun j=>windowMeaning b s v n j.castSucc) j=_
      rw [ih]
      refine Fin.cases ?_ (fun j=>?_) j
      · change s.meaning (FiniteWindow.args (fun j=>Nat.brecOn (motive:=fun _=>Nat) (n+(w-j.val)) F) n v)=
          Nat.brecOn (motive:=fun _=>Nat) (n.succ+(w-(0:Fin (w+1)).val)) F
        have hn:n.succ+(w-(0:Fin (w+1)).val)=n+(w+1):=by simp;omega
        rw [hn,brecState,belowStatePrefix]
        exact (hS n _ _).symm
      · change Nat.brecOn (motive:=fun _=>Nat) (n+(w-j.castSucc.val)) F=
          Nat.brecOn (motive:=fun _=>Nat) (n.succ+(w-j.succ.val)) F
        congr 1
        simp only [Fin.val_castSucc,Fin.val_succ]
        have h:=j.isLt
        omega
  rw [eq]
  change Nat.brecOn (motive:=fun _=>Nat) n F=Nat.brecOn (motive:=fun _=>Nat) (n+(w-(Fin.last w).val)) F
  have z:n+(w-(Fin.last w).val)=n:=by simp
  rw [z]

/-- Construct a fully explicit finite vector in the original PR syntax. -/
private def vector (xs : Array (TSyntax `term)) : MetaM (TSyntax `term) := do
  let mut v ← `(Fin.elim0)
  for x in xs.toList.reverse do v ← `(Aperture.PRA.push $x $v)
  pure v

private def proj (n i : Nat) : MetaM (TSyntax `term) :=
  `((StandardProgram.projection ⟨$(quote i),by decide⟩ : StandardProgram $(quote n)))

/-- Additional search fuel, in candidate widths, beyond the finite
syntactic size of the equation-compiler body. There is no theorem-level
window-size bound. -/
register_option pra.windowExtraFuel : Nat := {
  defValue := 0
  descr := "Extra candidate widths for statically finite Nat.brecOn lookback inference" }

private partial def localNatVector (n:Nat)(xs:Array Expr)(f:Array Expr→MetaM (TSyntax `term)):
    MetaM (TSyntax `term) := do
  if n=0 then f xs
  else
    withLocalDeclD (Name.mkSimple s!"history{xs.size}") (mkConst ``Nat) fun x=>
      localNatVector (n-1) (xs.push x) f

private def packBelow (xs:Array Expr)(tail:Expr):MetaM Expr := do
  let mut r:=tail
  for x in xs.toList.reverse do
    r←mkAppM ``PProd.mk #[x,r]
  pure r

/-- Construct a dependent finite case proof of literal initial equations.
Each case receives its exact dependent motive (not a syntactically
generated nondependent lambda with implicit motive inference). -/
private partial def finiteReflProof (ty:Expr):MetaM Expr := do
  let ty←whnf (←instantiateMVars ty)
  let .forallE name dom body bi:=ty | throwError "Expected a fixed finite initial-value goal"
  unless dom.getAppFn.isConstOf ``Fin do throwError "Expected finite window index"
  let width ← whnf (←instantiateMVars dom.getAppArgs.back!)
  let some n←getNatValue? width | throwError "Window width is not a literal numeral: {width}"
  withLocalDecl name bi dom fun j=>do
    let goal:=body.instantiate1 j
    if n=0 then
      let proof←mkAppOptM ``Fin.elim0 #[some goal,some j]
      return ←mkLambdaFVars #[j] proof
    let motive:=Expr.lam name dom body bi
    let app:=mkAppN (mkConst ``Fin.cases [Level.zero]) #[mkNatLit (n-1),motive]
    let .forallE _ baseType _ _←whnf (←inferType app) | throwError "Expected initial-base premise"
    let baseType←whnf baseType
    unless baseType.getAppFn.isConstOf ``Eq do throwError "Expected a literal initial equality"
    let refl←mkEqRefl baseType.getAppArgs[1]!
    unless ← isDefEq (←inferType refl) baseType do
      throwError "Initial window equality is not definitional: {baseType}"
    let app:=mkApp app refl
    let .forallE _ tailType _ _←whnf (←inferType app) | throwError "Expected finite-tail premise"
    let rest←finiteReflProof tailType
    mkLambdaFVars #[j] (mkAppN app #[rest,j])

open Lean Elab Tactic in
elab "pra_finite_init" : tactic => do
  withMainContext do
    let proof←finiteReflProof (←(←getMainGoal).getType)
    closeMainGoal `pra_finite_init proof

/-- Reflect a transparent ordinary Nat definition made of registered PR
operations, numerals, projections, composition and nondependent Nat.rec.
The generated dictionary is subsequently proved in Lean, with exact
standard interpretation at the source definition; syntax inspection alone
does not constitute that proof. -/
private partial def reflect (xs : Array Expr) (e : Expr) : MetaM (TSyntax `term) := do
  let e := e.headBeta
  if let .letE _ _ value body _ := e then return ← reflect xs (body.instantiate1 value)
  if let .proj .. := e then
    let w ← withReducible (whnf e)
    if w != e then return ← reflect xs w
  if let some i := xs.toList.idxOf? e then return ← proj xs.size i
  if let some n ← getNatValue? e then return ← `(StandardProgram.literal $(quote xs.size) $(quote n))
  let args:=e.getAppArgs
  let head:=e.getAppFn.constName?
  if head==some ``ite then
    unless args.size==5 do throwError "PR definition: unexpected conditional"
    let condition:=args[1]!
    let cs:=condition.getAppArgs
    let pname:=condition.getAppFn.constName?
    unless cs.size≥2 do throwError "PR definition: expected numerical comparison"
    let a:=cs[cs.size-2]!
    let b:=cs[cs.size-1]!
    let result←if pname==some ``Eq && (←isDefEq (←inferType a) (mkConst ``Nat)) && (←isDefEq condition (←mkEq a b)) then
        pure (mkIdent ``StandardProgram.ifEq)
      else if (pname==some ``LT.lt || pname==some ``Nat.lt) &&
        (←isDefEq condition (mkApp2 (mkConst ``Nat.lt) a b)) then
        pure (mkIdent ``StandardProgram.ifLt)
      else if (pname==some ``LE.le || pname==some ``Nat.le) &&
        (←isDefEq condition (mkApp2 (mkConst ``Nat.le) a b)) then
        pure (mkIdent ``StandardProgram.ifLe)
      else throwError "PR definition: conditional must test an ordinary Nat equality/order comparison"
    let x←reflect xs a
    let y←reflect xs b
    let u←reflect xs args[3]!
    let v←reflect xs args[4]!
    return ← `(($result $x $y $u $v : StandardProgram $(quote xs.size)))
  let mapped := match head with
    | some ``HAdd.hAdd=>some ``Nat.add
    | some ``HSub.hSub=>some ``Nat.sub
    | some ``HMul.hMul=>some ``Nat.mul
    | some ``HPow.hPow=>some ``Nat.pow
    | some ``HMod.hMod=>some ``Nat.mod
    | some ``HDiv.hDiv=>some ``Nat.div
    | _=>head
  if let some source:=mapped then
    if let some r:=(NatProof.availableOperations (←getEnv)).find? (fun r=>r.source==source) then
      let inputs:=args.extract (args.size-r.arity) args.size
      unless ← isDefEq e (mkAppN (mkConst source) inputs) do
        throwError "PR definition: noncanonical overloaded operation {e}"
      let ps←inputs.mapM (reflect xs)
      let vs←vector ps
      let d:=mkIdent r.dictionary
      return ← `((StandardProgram.applyOperation $d $vs : StandardProgram $(quote xs.size)))
  if head==some ``Nat.brecOn then
    unless args.size==3 do throwError "PR definition: unexpected equation-compiler recursor"
    let motive:=args[0]!
    let body:=args[2]!
    let captured:=xs.filter fun x=>body.containsFVar x.fvarId!
    let b←withReducible (whnf (mkAppN body #[mkNatLit 0,mkConst ``PUnit.unit [Level.succ Level.zero]]))
    let base←reflect captured b
    let major←reflect xs args[1]!
    let cs←captured.mapM (reflect xs)
    let v←vector cs
    -- Prefer the smaller original one-value representation whenever
    -- the syntactic readback does not inspect the older-results tail.
    let immediate ← try
      let step←withLocalDeclD `i (mkConst ``Nat) fun i=>do
        unless ← isDefEq ((mkApp motive i).headBeta) (mkConst ``Nat) do
          throwError "PR definition: course-of-values result is not the constant Nat type"
        withLocalDeclD `acc (mkConst ``Nat) fun acc=>do
          let below:=mkApp2 (mkConst ``Nat.below [Level.succ Level.zero]) motive i
          withLocalDeclD `tail below fun tail=>do
            let pair←mkAppM ``PProd.mk #[acc,tail]
            let e←withReducible (whnf (mkAppN body #[mkApp (mkConst ``Nat.succ) i,pair]))
            reflect (#[acc,i]++captured) e
      pure (some step)
    catch _ => pure none
    if let some step:=immediate then
      return ← `((StandardProgram.recursion $base $step $major $v : StandardProgram $(quote xs.size)))
    -- Preserve the optimized two-value representation when possible.
    -- A larger fixed prefix is attempted only if this reification fails.
    let two ← try
      let base1←withLocalDeclD `previous (mkConst ``Nat) fun a=>do
        let pair←mkAppM ``PProd.mk #[a,mkConst ``PUnit.unit [Level.succ Level.zero]]
        let e←withReducible (whnf (mkAppN body #[mkNatLit 1,pair]))
        reflect captured e
      let step←withLocalDeclD `i (mkConst ``Nat) fun i=>do
        unless ← isDefEq ((mkApp motive i).headBeta) (mkConst ``Nat) do
          throwError "PR definition: course-of-values result is not the constant Nat type"
        withLocalDeclD `newer (mkConst ``Nat) fun a=>withLocalDeclD `older (mkConst ``Nat) fun b=>do
          let below:=mkApp2 (mkConst ``Nat.below [Level.succ Level.zero]) motive i
          withLocalDeclD `tail below fun tail=>do
            let rest←mkAppM ``PProd.mk #[b,tail]
            let state←mkAppM ``PProd.mk #[a,rest]
            let n:=mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) i)
            let e←withReducible (whnf (mkAppN body #[n,state]))
            reflect (#[a,b,i]++captured) e
      pure (some (← `((StandardProgram.twoRecursion $base $base1 $step $major $v : StandardProgram $(quote xs.size)))))
    catch _ => pure none
    if let some two:=two then return two
    -- Any larger fixed width uses the same packed vector compiler.
    -- Scan the finite equation-compiler syntax for a sufficient
    -- search budget; a caller may extend it for unusual helpers.
    let extra:=pra.windowExtraFuel.get (←getOptions)
    let bodySize:=body.sizeWithoutSharing
    let codeSize←match body.getAppFn.constName? with
      | some c=>do
        let ci←getConstInfo c
        pure (((ci.value? (allowOpaque:=false)).map (fun e=>e.sizeWithoutSharing)).getD 0)
      | none=>pure 0
    for width in List.range (bodySize+codeSize+extra+1) do
      if width<3 then continue
      let attempt←try
        -- Initial values are actual finite source expressions, built
        -- by applying the same course function to its prior values.
        let mut raw : Array Expr := #[]
        let mut initial : Array (TSyntax `term) := #[]
        for j in List.range width do
          let t←packBelow raw.reverse (mkConst ``PUnit.unit [Level.succ Level.zero])
          let e←withReducible (whnf (mkAppN body #[mkNatLit j,t]))
          let b←reflect captured e
          raw:=raw.push e
          initial:=initial.push b
        let bvec←vector initial.reverse
        let step←withLocalDeclD `i (mkConst ``Nat) fun i=>do
          unless ←isDefEq ((mkApp motive i).headBeta) (mkConst ``Nat) do
            throwError "PR definition: course-of-values result is not the constant Nat type"
          localNatVector width #[] fun hs=>do
            let below:=mkApp2 (mkConst ``Nat.below [Level.succ Level.zero]) motive i
            withLocalDeclD `tail below fun tail=>do
              let state←packBelow hs tail
              let n:=(List.range width).foldl (fun x _=>mkApp (mkConst ``Nat.succ) x) i
              let e←withReducible (whnf (mkAppN body #[n,state]))
              reflect (hs++#[i]++captured) e
        pure (some (← `((StandardProgram.windowRecursion $bvec $step $major $v : StandardProgram $(quote xs.size)))))
      catch _=>pure none
      if let some result:=attempt then return result
    throwError "PR definition: could not certify a fixed finite history; dynamic or deeper unsupported access remains"
  if head==some ``Nat.rec || head==some ``Nat.recAux then
    unless args.size==4 do throwError "PR definition: unexpected recursor application"
    let motive:=args[0]!
    let captured:=xs.filter fun x=>
      args[1]!.containsFVar x.fvarId! || args[2]!.containsFVar x.fvarId!
    let base←reflect captured args[1]!
    let step←withLocalDeclD `i (mkConst ``Nat) fun i=>do
      unless ← isDefEq ((mkApp motive i).headBeta) (mkConst ``Nat) do
        throwError "PR definition: recursion motive is not the constant Nat type"
      withLocalDeclD `acc (mkConst ``Nat) fun acc=>
        reflect (#[acc,i]++captured) ((mkAppN args[2]! #[i,acc]).headBeta)
    let major←reflect xs args[3]!
    let cs←captured.mapM (reflect xs)
    let v←vector cs
    return ← `((StandardProgram.recursion $base $step $major $v : StandardProgram $(quote xs.size)))
  throwError "PR definition: unsupported source expression {e}; use explicit primitive recursion or a registered PR operation"

private def compileOperation (decl : Name) : CommandElabM Name := do
  if let some r:=(NatProof.availableOperations (←getEnv)).find? (fun r=>r.source==decl) then
    return r.dictionary
  let (arity,program)←liftTermElabM do
    let ci←getConstInfo decl
    let some body:=ci.value? (allowOpaque:=false) |
      throwError "PR definition: source definition body unavailable"
    forallTelescope ci.type fun xs ty=>do
      unless ← isDefEq ty (mkConst ``Nat) do throwError "PR definition: Nat result required"
      for x in xs do unless ← isDefEq (←inferType x) (mkConst ``Nat) do
        throwError "PR definition: Nat inputs required"
      pure (xs.size,←reflect xs ((mkAppN body xs).headBeta))
  let certifiedName:=decl.appendAfter "_pra_standard"
  let cid:=mkIdent ((Name.str .anonymous "_root_")++certifiedName)
  elabCommand (← `(def $cid : StandardProgram $(quote arity) := $program))
  let c:=mkIdent certifiedName
  let programName:=decl.appendAfter "_pra_program"
  let pid:=mkIdent ((Name.str .anonymous "_root_")++programName)
  elabCommand (← `(def $pid : PR $(quote arity) := ($c).program))
  let p:=mkIdent programName
  let sourceId:=mkIdent decl
  let args←(List.range arity).toArray.mapM fun i=>`(v $(quote i))
  let host←`(fun v : Fin $(quote arity)→Nat=>$sourceId $args*)
  let dict:=decl.appendAfter "_pra_dictionary"
  let did:=mkIdent ((Name.str .anonymous "_root_")++dict)
  elabCommand (← `(def $did : LeanToPRA.ModelOperation LeanToPRA.naturalRepresentation $(quote arity) $host where
    program := $p
    read := fun _ _ v=>eval $p v
    exactProgram := by intro M _ _ v; rfl
    exactStandard := by
      intro v
      change ($c).program.eval v=_
      rw [($c).correct]
      first
      | rfl
      | symm
        delta $sourceId
        apply immediateBrec <;> intros <;> rfl
      | symm
        change $sourceId $args* = ($c).meaning v
        delta $sourceId
        unfold $c StandardProgram.twoRecursion
        apply twoBrecProgram <;> intros <;> rfl
      | symm
        change $sourceId $args* = ($c).meaning v
        delta $sourceId
        unfold $c StandardProgram.windowRecursion
        apply windowBrecProgram
        · pra_finite_init
        · intros; rfl))
  if (←get).messages.hasErrors then
    throwError "PR definition: exact standard representation proof failed; supply a checked operation dictionary"
  let dictId:=mkIdent dict
  elabCommand (← `(pra_register_nat_operation $sourceId using $dictId))
  pure (decl.appendAfter "_pra_operation")

def backend : LeanToCalculus.Backend where
  name:=`PRA.NatOperation
  compile:=compileOperation

elab "pra_compile_nat_operation " source:ident : command => do
  let decl←resolveGlobalConstNoOverload source
  let _←LeanToCalculus.runWith backend decl (fun env n=>
    LeanToCalculus.sourceAttribute.hasTag env n &&
      match env.find? n with
      | some (.defnInfo _)=>true
      | _=>false)

end LeanToPRA.PRDefinition
