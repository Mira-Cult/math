import LeanToPRA.NatProof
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

/-- Construct a fully explicit finite vector in the original PR syntax. -/
private def vector (xs : Array (TSyntax `term)) : MetaM (TSyntax `term) := do
  let mut v ← `(Fin.elim0)
  for x in xs.toList.reverse do v ← `(Aperture.PRA.push $x $v)
  pure v

private def proj (n i : Nat) : MetaM (TSyntax `term) :=
  `((StandardProgram.projection ⟨$(quote i),by decide⟩ : StandardProgram $(quote n)))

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
    let step←withLocalDeclD `i (mkConst ``Nat) fun i=>do
      unless ← isDefEq ((mkApp motive i).headBeta) (mkConst ``Nat) do
        throwError "PR definition: course-of-values result is not the constant Nat type"
      withLocalDeclD `acc (mkConst ``Nat) fun acc=>do
        let below:=mkApp2 (mkConst ``Nat.below [Level.succ Level.zero]) motive i
        withLocalDeclD `tail below fun tail=>do
          let pair←mkAppM ``PProd.mk #[acc,tail]
          let e←withReducible (whnf (mkAppN body #[mkApp (mkConst ``Nat.succ) i,pair]))
          -- Tail is deliberately not a represented variable. Any nontrivial
          -- access to older recursive results is rejected here.
          reflect (#[acc,i]++captured) e
    let major←reflect xs args[1]!
    let cs←captured.mapM (reflect xs)
    let v←vector cs
    return ← `((StandardProgram.recursion $base $step $major $v : StandardProgram $(quote xs.size)))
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
        apply immediateBrec <;> intros <;> rfl))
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
