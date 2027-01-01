import LeanToPRA.OperationDictionary
import PRALogic.ModelAutomation.PackedArithmetic

/-! First proof-term backend for ordinary Nat equations. It inspects actual
Lean theorem bodies and rebuilds only supported equational inferences in
an arbitrary PRA model. Standard-Nat theorem truth is never used as a
proof of its all-model interpretation. -/
set_option autoImplicit false
namespace LeanToPRA.NatProof
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Lean Meta Elab Command Term

theorem at2PlusE {M : Type} [Ops M] (x y : M) :
    at2 plus x y=y ⊕ₚ x := rfl
theorem at2MinusE {M : Type} [Ops M] (x y : M) :
    at2 minus x y=y ⊖ₚ x := rfl

/-- Original Cantor pairing as a represented binary Nat operation. -/
def pairingDictionary : ModelOperation naturalRepresentation 2
    (fun v=>Aperture.Batch.encode (v 0) (v 1)) where
  program:=Aperture.Code.pair (.proj 0) (.proj 1)
  read:=fun _ _ v=>eval (Aperture.Code.pair (.proj 0) (.proj 1)) v
  exactProgram:=by intro M _ _ v; rfl
  exactStandard:=by
    intro v
    change (Aperture.Code.pair (.proj 0) (.proj 1)).eval v=_
    rw [runPair]
    rfl

def pairRead {M : Type} [Ops M] (x y : M) : M :=
  pairingDictionary.read M (push x (push y Fin.elim0))

/-- A source-symbol dictionary records the actual source constant, model
operation, finite arity and a checked standard-meaning declaration.
The compiler's output is additionally checked in all PRA models. -/
structure OperationRule where
  source : Name
  model : Name
  arity : Nat
  dictionary : Name
  deriving Inhabited

def operations : Array OperationRule := #[
  ⟨``Nat.add,``NatOperations.addRead,2,``NatOperations.addition⟩,
  ⟨``Nat.mul,``NatOperations.mulRead,2,``NatOperations.multiplication⟩,
  ⟨``Nat.pow,``NatOperations.powRead,2,``NatOperations.exponentiation⟩,
  ⟨``Nat.mod,``NatOperations.modRead,2,``NatOperations.remainderOperation⟩,
  ⟨``Nat.div,``NatOperations.divRead,2,``NatOperations.quotientOperation⟩,
  ⟨``Nat.pred,``NatOperations.predRead,1,``NatOperations.predecessor⟩,
  ⟨``Nat.sub,``NatOperations.subRead,2,``NatOperations.subtraction⟩,
  ⟨``Nat.succ,``NatOperations.succRead,1,``NatOperations.successor⟩,
  ⟨``Aperture.Batch.encode,``pairRead,2,``pairingDictionary⟩]

/-- Additional concrete operation dictionaries are stored persistently. Every
registration constructs a checked dictionary at precisely the source constant
and a model function whose body is that dictionary's interpretation. -/
initialize operationRegistry : SimplePersistentEnvExtension OperationRule (Array OperationRule) ←
  registerSimplePersistentEnvExtension {
    name := `praNatOperationRegistry
    addEntryFn := Array.push
    addImportedFn := fun entries=>entries.foldl (fun acc xs=>acc++xs) #[] }

def availableOperations (env : Environment) : Array OperationRule :=
  operations ++ operationRegistry.getState env

/-- Register an ordinary Nat-valued operation of fixed finite arity. The
provided dictionary must have exact standard meaning at the nominated source
constant, as well as a verified arbitrary-model PR interpretation. -/
elab "pra_register_nat_operation " source:ident " using " dictionary:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let supplied ← resolveGlobalConstNoOverload dictionary
  unless (availableOperations (←getEnv)).all (fun r=>r.source != decl) do
    throwError "Nat proof compiler: operation {decl} is already registered"
  let arity ← liftTermElabM do
    let ci ← getConstInfo decl
    forallTelescope ci.type fun xs result => do
      unless ← isDefEq result (mkConst ``Nat) do
        throwError "Nat operation registration requires a Nat result"
      for x in xs do
        unless ← isDefEq (←inferType x) (mkConst ``Nat) do
          throwError "Nat operation registration requires Nat arguments"
      pure xs.size
  let indices := (List.range arity).toArray
  let sourceId := mkIdent decl
  let args ← indices.mapM fun i => `(v $(quote i))
  let host ← `(fun v : Fin $(quote arity) → Nat => $sourceId $args*)
  let checked := decl.appendAfter "_pra_operation"
  let checkedId := mkIdent ((Name.str .anonymous "_root_") ++ checked)
  let suppliedId := mkIdent supplied
  let dType ← `(ModelOperation naturalRepresentation $(quote arity) $host)
  elabCommand (← `(def $checkedId : $dType := $suppliedId))
  let names := indices.map (fun i=>mkIdent (Name.mkSimple s!"a{i}"))
  let read := decl.appendAfter "_pra_read"
  let readId := mkIdent ((Name.str .anonymous "_root_") ++ read)
  let dId := mkIdent checked
  let mut v ← `(Fin.elim0)
  for a in names.toList.reverse do
    v ← `(push $a $v)
  if arity=0 then
    elabCommand (← `(def $readId {M : Type} [Ops M] : M := ($dId).read M $v))
  else
    elabCommand (← `(def $readId {M : Type} [Ops M] ($names* : M) : M := ($dId).read M $v))
  if (←get).messages.hasErrors then
    throwError "Nat operation registration: supplied dictionary does not check at the exact source operation"
  let axioms ← Lean.collectAxioms checked
  unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "Nat operation registration: unsupported axioms {axioms}"
  modifyEnv (operationRegistry.addEntry · ⟨decl,read,arity,checked⟩)
  logInfo m!"Registered literal PR operation {decl} → {read}"

theorem leTransRead {M : Type} [Ops M] [Model M] (x y z:M)
    (h:LEq x y)(k:LEq y z):LEq x z:=leTrans h k

/-- Registered proof rules are actual model-uniform theorem constants,
not flags asserting that a theorem of Nat is arithmetically sound. The
kernel checks every instantiation against the reified endpoint. -/
def lemmaRules : Array (Name × Name) := #[
  (``Nat.add_comm,``addComm),(``Nat.add_assoc,``addAssoc),
  (``Nat.zero_add,``addZero),(``Nat.add_zero,``addZ),
  (``Nat.succ_add,``addSucc),(``Nat.add_succ,``addS),
  (``Nat.zero_mul,``NatOperations.mulReadZ),(``Nat.succ_mul,``NatOperations.mulReadS),
  (``Nat.mul_zero,``NatOperations.mulReadRightZ),(``Nat.mul_succ,``NatOperations.mulReadRightS),
  (``Nat.mul_comm,``NatOperations.mulReadComm),(``Nat.mul_assoc,``NatOperations.mulReadAssoc),
  (``Nat.add_mul,``NatOperations.mulReadAdd),(``Nat.mul_add,``NatOperations.mulReadAddRight),
  (``Nat.pow_zero,``NatOperations.powReadZero),(``Nat.pow_succ,``NatOperations.powReadSucc),
  (``Nat.zero_mod,``NatOperations.modReadZeroLeft),(``Nat.mod_zero,``NatOperations.modReadZeroRight),
  (``Nat.zero_div,``NatOperations.divReadZeroLeft),(``Nat.div_zero,``NatOperations.divReadZeroRight),
  (``Nat.pred_zero,``NatOperations.predReadZero),(``Nat.pred_succ,``NatOperations.predReadSucc),
  (``Nat.le_refl,``leR),(``Nat.zero_le,``leZ),(``Nat.le_trans,``leTransRead),
  (``Nat.lt_irrefl,``notLT),
  (``Nat.sub_self,``subSelf),(``Nat.sub_zero,``subZ),
  (``Nat.zero_sub,``subZero)]

private def indexed (xs : Array Expr) (e : Expr) : Option Nat := xs.toList.idxOf? e

private partial def quoteNat (xs : Array Expr) (ns : Array (TSyntax `ident)) (e : Expr) :
    MetaM (TSyntax `term) := do
  let e := e.headBeta
  if let .letE _ _ value body _ := e then return ← quoteNat xs ns (body.instantiate1 value)
  if let some i := indexed xs e then return ⟨ns[i]!.raw⟩
  let args := e.getAppArgs
  let head := e.getAppFn.constName?
  if head==some ``Aperture.KB.pack then
    /- Only a finite syntactic list is accepted here. It is the original
    canonical pack, not an encoding of an arbitrary Lean list function. -/
    let rec packList (l : Expr) : MetaM (TSyntax `term) := do
      let l←whnf l
      let as:=l.getAppArgs
      if l.getAppFn.isConstOf ``List.nil then `(Aperture.PRA.Z)
      else if l.getAppFn.isConstOf ``List.cons then
        let a←quoteNat xs ns as[1]!
        let b←packList as[2]!
        `(Aperture.PRA.S (pairRead $a $b))
      else throwError "Nat proof compiler: pack requires an explicit finite list of represented terms"
    return ←packList args[0]!
  /- These are the original standard evaluators of a fixed PR program,
  not arbitrary functions of Nat. Their model versions have exactly the
  same program and input order. -/
  if head==some ``Aperture.Bridge.test || head==some ``Aperture.Code.unary then
    let program := args[0]!
    unless !program.hasFVar && !program.hasLooseBVars && !program.hasMVar do
      throwError "Nat proof compiler: expected a fixed closed PR program"
    let some programName := program.constName? |
      throwError "Nat proof compiler: name the fixed PR program or register its operation dictionary"
    let p : TSyntax `term := ⟨(mkIdent programName).raw⟩
    if head==some ``Aperture.Bridge.test then
      let a ← quoteNat xs ns args[1]!
      let b ← quoteNat xs ns args[2]!
      return ← `(Aperture.PRA.at2 $p $a $b)
    else
      let a ← quoteNat xs ns args[1]!
      return ← `(Aperture.PRA.at1 $p $a)
  let mapped : Option Name :=
    match head with
    | some ``HAdd.hAdd => some ``Nat.add
    | some ``HSub.hSub => some ``Nat.sub
    | some ``HMul.hMul => some ``Nat.mul
    | some ``HPow.hPow => some ``Nat.pow
    | some ``HMod.hMod => some ``Nat.mod
    | some ``HDiv.hDiv => some ``Nat.div
    | _ => head
  if let some source := mapped then
    if let some r := (availableOperations (←getEnv)).find? (fun r=>r.source==source) then
      unless ← isDefEq (←inferType e) (mkConst ``Nat) do
        throwError "Nat proof compiler: operation does not have the registered source type"
      let inputs := args.extract (args.size-r.arity) args.size
      unless ← isDefEq e (mkAppN (mkConst source) inputs) do
        throwError "Nat proof compiler: noncanonical overloaded operation {e}"
      let as ← inputs.mapM (quoteNat xs ns)
      let f : TSyntax `term := ⟨(mkIdent r.model).raw⟩
      return ← `($f $as*)
  if let some n ← getNatValue? e then
    let modelType := mkIdent `M
    return ← `((lit $(quote n) : $modelType))
  throwError "Nat proof compiler: unsupported source term {e}"

private partial def quoteAny (xs : Array Expr) (ns : Array (TSyntax `ident)) (e : Expr) :
    MetaM (TSyntax `term) := do
  let e := e.headBeta
  let as:=e.getAppArgs
  if e.getAppFn.isConstOf ``Eq then
    let t ← quoteNat xs ns as[1]!
    let u ← quoteNat xs ns as[2]!
    `($t = $u)
  else if e.getAppFn.isConstOf ``Ne then
    let t←quoteNat xs ns as[1]!
    let u←quoteNat xs ns as[2]!
    `($t ≠ $u)
  else if e.getAppFn.isConstOf ``LT.lt || e.getAppFn.isConstOf ``Nat.lt ||
      e.getAppFn.isConstOf ``LE.le || e.getAppFn.isConstOf ``Nat.le then
    let x:=as[as.size-2]!
    let y:=as.back!
    let t←quoteNat xs ns x
    let u←quoteNat xs ns y
    if ←isDefEq e (mkApp2 (mkConst ``Nat.lt) x y) then `(Aperture.PRA.Packed.LTh $t $u)
    else if ←isDefEq e (mkApp2 (mkConst ``Nat.le) x y) then `(Aperture.PRA.Packed.LEq $t $u)
    else throwError "Nat proof compiler: noncanonical overloaded comparison"
  else if e.isConstOf ``False then `(False)
  else if e.isConstOf ``True then `(False → False)
  else if e.getAppFn.isConstOf ``Iff then
    let l←quoteAny xs ns as[0]!
    let r←quoteAny xs ns as[1]!
    `(($l → $r) ∧ ($r → $l))
  else if e.getAppFn.isConstOf ``And || e.getAppFn.isConstOf ``Or then
    let l←quoteAny xs ns as[0]!
    let r←quoteAny xs ns as[1]!
    if e.getAppFn.isConstOf ``And then `($l ∧ $r) else `($l ∨ $r)
  else if e.getAppFn.isConstOf ``Not then
    let p←quoteAny xs ns as[0]!
    `(¬ $p)
  else if let .forallE _ p q _:=e then
    unless (←isProp p) && !q.hasLooseBVars do
      throwError "Nat proof compiler: expected an independent quantifier-free implication"
    let a←quoteAny xs ns p
    let b←quoteAny xs ns q
    `($a → $b)
  else if ← isDefEq (←inferType e) (mkConst ``Nat) then
    quoteNat xs ns e
  else
    throwError "Nat proof compiler: unsupported proposition or term {e}"

private partial def quoteProof (xs : Array Expr) (ns : Array (TSyntax `ident)) (pr : Expr)
    (hyps : Array (Expr × TSyntax `ident) := #[]) : MetaM (TSyntax `term) := do
  let pr := pr.headBeta
  if let .letE _ ty val body _ := pr then
    unless ← isProp ty do
      throwError "Nat proof compiler: only proof-valued local sharing is currently supported"
    let name:=mkIdent (Name.mkSimple s!"shared{hyps.size}")
    let v←quoteProof xs ns val hyps
    let b←withLetDecl name.getId ty val fun x=>
      quoteProof xs ns (body.instantiate1 x) (hyps.push (x,name))
    return ← `(let $name := $v; $b)
  if let .lam _ ty body _:=pr then
    unless ←isProp ty do throwError "Nat proof compiler: only proof-valued local lambdas are supported"
    let name:=mkIdent (Name.mkSimple s!"premise{hyps.size}")
    let b←withLocalDeclD name.getId ty fun x=>
      quoteProof xs ns (body.instantiate1 x) (hyps.push (x,name))
    return ← `(fun $name=>$b)
  if let some h := hyps.find? (fun h=>h.1==pr.getAppFn) then
    let args←pr.getAppArgs.mapM (fun a=>quoteProof xs ns a hyps)
    return ← `($(h.2) $args*)
  if let .proj name i body:=pr then
    unless name==``And || name==``Iff do throwError "Nat proof compiler: unsupported proof projection {pr}"
    let h←quoteProof xs ns body hyps
    if i==0 then return ← `(And.left $h)
    else if i==1 then return ← `(And.right $h)
    else throwError "Nat proof compiler: noncanonical conjunction projection"
  let args := pr.getAppArgs
  match pr.getAppFn.constName? with
  | some ``True.intro => `(fun h=>h)
  | some ``And.intro | some ``Iff.intro =>
    let p←quoteProof xs ns args[args.size-2]! hyps
    let q←quoteProof xs ns args.back! hyps
    `(And.intro $p $q)
  | some ``And.left | some ``And.right =>
    let h←quoteProof xs ns args.back! hyps
    if pr.getAppFn.isConstOf ``And.left then `(And.left $h) else `(And.right $h)
  | some ``Iff.mp | some ``Iff.mpr =>
    let h←quoteProof xs ns args[args.size-2]! hyps
    let p←quoteProof xs ns args.back! hyps
    if pr.getAppFn.isConstOf ``Iff.mp then `(And.left $h $p) else `(And.right $h $p)
  | some ``Or.inl | some ``Or.inr =>
    let h←quoteProof xs ns args.back! hyps
    if pr.getAppFn.isConstOf ``Or.inl then `(Or.inl $h) else `(Or.inr $h)
  | some ``Or.elim =>
    let h←quoteProof xs ns args[args.size-3]! hyps
    let l←quoteProof xs ns args[args.size-2]! hyps
    let r←quoteProof xs ns args.back! hyps
    `(Or.elim $h $l $r)
  | some ``Or.casesOn | some ``Or.rec =>
    unless args.size==6 do throwError "Nat proof compiler: unexpected disjunction recursor"
    let major:=if pr.getAppFn.isConstOf ``Or.casesOn then args[3]! else args[5]!
    let left:=if pr.getAppFn.isConstOf ``Or.casesOn then args[4]! else args[3]!
    let right:=if pr.getAppFn.isConstOf ``Or.casesOn then args[5]! else args[4]!
    withLocalDeclD `choice (←inferType major) fun x=>do
      if ((mkApp args[2]! x).headBeta).containsFVar x.fvarId! then
        throwError "Nat proof compiler: dependent disjunction elimination is unsupported"
    let h←quoteProof xs ns major hyps
    let l←quoteProof xs ns left hyps
    let r←quoteProof xs ns right hyps
    `(Or.elim $h $l $r)
  | some ``And.casesOn | some ``And.rec =>
    unless args.size==5 do throwError "Nat proof compiler: unexpected conjunction recursor"
    let major:=if pr.getAppFn.isConstOf ``And.casesOn then args[3]! else args[4]!
    let branch:=if pr.getAppFn.isConstOf ``And.casesOn then args[4]! else args[3]!
    withLocalDeclD `choice (←inferType major) fun x=>do
      if ((mkApp args[2]! x).headBeta).containsFVar x.fvarId! then
        throwError "Nat proof compiler: dependent conjunction elimination is unsupported"
    let h←quoteProof xs ns major hyps
    let f←quoteProof xs ns branch hyps
    `($f (And.left $h) (And.right $h))
  | some ``False.elim =>
    let h←quoteProof xs ns args.back! hyps
    `(False.elim $h)
  | some ``Eq.refl | some ``rfl =>
    let t ← quoteAny xs ns args[1]!
    `(Eq.refl $t)
  | some ``Eq.symm =>
    let p ← quoteProof xs ns args.back! hyps
    `(Eq.symm $p)
  | some ``Eq.trans | some ``Trans.trans =>
    let p ← quoteProof xs ns args[args.size-2]! hyps
    let q ← quoteProof xs ns args.back! hyps
    `(Eq.trans $p $q)
  | some ``id => quoteProof xs ns args.back! hyps
  | some ``Eq.mpr =>
    let p ← quoteProof xs ns args[args.size-2]! hyps
    let q ← quoteProof xs ns args.back! hyps
    `(Eq.mpr $p $q)
  | some ``Eq.mp =>
    let p ← quoteProof xs ns args[args.size-2]! hyps
    let q ← quoteProof xs ns args.back! hyps
    `(Eq.mp $p $q)
  | some ``congrArg =>
    unless ← isDefEq args[0]! (mkConst ``Nat) do
      throwError "Nat proof compiler: congruence argument is not of the represented Nat type"
    let f := args[4]!
    let i := mkIdent (Name.mkSimple s!"b{xs.size}")
    let body ← withLocalDeclD i.getId (mkConst ``Nat) fun x =>
      quoteAny (xs.push x) (ns.push i) (mkApp f x)
    let h ← quoteProof xs ns args.back! hyps
    `(congrArg (fun $i => $body) $h)
  | some ``Nat.rec | some ``Nat.recAux =>
    let motive := args[0]!
    let i := mkIdent (Name.mkSimple s!"b{xs.size}")
    let ih := mkIdent (Name.mkSimple s!"ih{hyps.size}")
    let (p,s) ← withLocalDeclD i.getId (mkConst ``Nat) fun x => do
      let predicate := (mkApp motive x).headBeta
      let p ← quoteAny (xs.push x) (ns.push i) predicate
      let s ← withLocalDeclD ih.getId predicate fun h =>
        quoteProof (xs.push x) (ns.push i) (mkAppN args[2]! #[x,h]) (hyps.push (h,ih))
      pure (p,s)
    let b ← quoteProof xs ns args[1]! hyps
    let major ← quoteNat xs ns args[3]!
    `(Aperture.PRA.Model.induction (fun $i => $p) (by pra_qf)
        (by first | (simp only [NatOperations.addReadE,NatOperations.subReadE,NatOperations.succReadE,at2PlusE,at2MinusE,lit,addZ,addS,subZ,subS]; done) | simpa only [NatOperations.addReadE,NatOperations.subReadE,NatOperations.succReadE,at2PlusE,at2MinusE,lit,addZ,addS,subZ,subS] using $b)
        (fun $i $ih => by first | (simp only [NatOperations.addReadE,NatOperations.subReadE,NatOperations.succReadE,at2PlusE,at2MinusE,lit,addZ,addS,subZ,subS]; done) | simpa only [NatOperations.addReadE,NatOperations.subReadE,NatOperations.succReadE,at2PlusE,at2MinusE,lit,addZ,addS,subZ,subS] using $s)
        $major)
  | some source =>
    let env ← getEnv
    let target :=
      match lemmaRules.find? (fun p=>p.1==source) with
      | some r=>some r.2
      | none=>if (LeanToCalculus.cached env `PRA.NatProof source).isSome then
          some (source.appendAfter "_nat_model") else none
    let some target := target |
      throwError "Nat proof compiler: unsupported proof dependency {source}; register a checked model lemma or compile its supported proof body"
    let as ← args.mapM (fun a=>do
      if ←isProp (←inferType a) then quoteProof xs ns a hyps else quoteNat xs ns a)
    let f : TSyntax `term := ⟨(mkIdent target).raw⟩
    if (lemmaRules.find? (fun p=>p.1==source)).isSome then
      `($f $as*)
    else
      `($f _ $as*)
  | none => throwError "Nat proof compiler: unsupported proof expression {pr}"

private partial def withNatBinders {α : Type} (ty : Expr) (xs : Array Expr)
    (k : Array Expr→Expr→MetaM α) : MetaM α := do
  match ty with
  | .forallE name domain body info =>
    if ←isDefEq domain (mkConst ``Nat) then
      withLocalDecl name info domain fun x=>withNatBinders (body.instantiate1 x) (xs.push x) k
    else k xs ty
  | _ => k xs ty

def sourceShape (source : Name) : MetaM (Array (TSyntax `ident) × TSyntax `term) := do
  let info ← getConstInfo source
  withNatBinders info.type #[] fun xs body => do
    let ns := (List.range xs.size).toArray.map (fun i=>mkIdent (Name.mkSimple s!"a{i}"))
    unless ←isProp body do throwError "Nat proof compiler: expected a quantifier-free proposition"
    pure (ns,←quoteAny xs ns body)

private def sourceData (source : Name) :
    MetaM (Array (TSyntax `ident) × TSyntax `term × TSyntax `term) := do
  let info ← getConstInfo source
  let some value := info.value? (allowOpaque:=true) |
    throwError "Nat proof compiler: source proof body unavailable"
  withNatBinders info.type #[] fun xs body => do
    let ns := (List.range xs.size).toArray.map (fun i=>mkIdent (Name.mkSimple s!"a{i}"))
    unless ←isProp body do throwError "Nat proof compiler: expected a quantifier-free proposition"
    let prop ← quoteAny xs ns body
    let rawProof ← quoteProof xs ns (mkAppN value xs)
    -- Nat's definitional equality may identify n+1 with n.succ while
    -- their literal PR model interpretations need an arithmetic proof.
    -- Preserve the exact quoted statement and use only verified
    -- all-model arithmetic equations for this final transport.
    let proof ← `(by
      first
      | exact $rawProof
      | simpa only [NatOperations.addReadE,NatOperations.subReadE,
          NatOperations.succReadE,at2PlusE,at2MinusE,lit,addZ,addS,subZ,subS] using $rawProof)
    pure (ns,prop,proof)

def backend : LeanToCalculus.Backend where
  name := `PRA.NatProof
  compile source := do
    let (xs,p,h) ← liftTermElabM (sourceData source)
    let model := source.appendAfter "_nat_model"
    let mName := mkIdent ((Name.str .anonymous "_root_") ++ model)
    let m := mkIdent `M
    if xs.isEmpty then
      elabCommand (← `(theorem $mName ($m : Type) [Ops $m] [Model $m] : $p := $h))
    else
      elabCommand (← `(theorem $mName ($m : Type) [Ops $m] [Model $m] ($xs* : $m) : $p := $h))
    let target := source.appendAfter "_nat_pra"
    let name := mkIdent ((Name.str .anonymous "_root_") ++ target)
    let modelId := mkIdent model
    elabCommand (← `(def $name : Compiled := pra_quote @$modelId))
    if (← get).messages.hasErrors then
      throwError "Nat proof compiler: translated proof failed kernel elaboration"
    let axioms ← Lean.collectAxioms target
    unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "Nat proof compiler: artifact contains unsupported axioms {axioms}"
    pure target

/-- Tagged ordinary arithmetic theorems are proof dependencies; tagged
primitive-recursive definitions belong to the separate operation backend. -/
def selectProof (env : Environment) (n : Name) : Bool :=
  LeanToCalculus.sourceAttribute.hasTag env n &&
    match env.find? n with
    | some (.thmInfo _)=>true
    | _=>false

elab "pra_compile_nat " source:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let (results,p) ← LeanToCalculus.runWith backend decl selectProof
  for r in results do logInfo m!"Nat proof → PRA: {r.source} → {r.target}"
  logInfo m!"Selected declarations: {p.order.size}; unselected frontier: {p.frontier.size}"

/-- Register a reusable source-library theorem using a supplied actual
model-uniform proof. The compiler reifies the source statement and the
kernel checks the counterpart at exactly that model formula; a registration
cannot assert an arbitrary theorem of Nat is valid in every model. -/
elab "pra_register_nat " source:ident " using " proof:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let proofName ← resolveGlobalConstNoOverload proof
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatProof decl).isNone do
    throwError "Nat proof compiler: a checked artifact already exists for {decl}"
  let (xs,p) ← liftTermElabM (sourceShape decl)
  let model := decl.appendAfter "_nat_model"
  let mName := mkIdent ((Name.str .anonymous "_root_") ++ model)
  let pr := mkIdent proofName
  let m := mkIdent `M
  if xs.isEmpty then
    elabCommand (← `(theorem $mName ($m : Type) [Ops $m] [Model $m] : $p := by apply $pr))
  else
    elabCommand (← `(theorem $mName ($m : Type) [Ops $m] [Model $m] ($xs* : $m) : $p := by apply $pr))
  let target := decl.appendAfter "_nat_pra"
  let name := mkIdent ((Name.str .anonymous "_root_") ++ target)
  let modelId := mkIdent model
  elabCommand (← `(def $name : Compiled := pra_quote @$modelId))
  if (←get).messages.hasErrors then
    throwError "Nat proof compiler: supplied model theorem does not match the reified source statement"
  let axioms ← Lean.collectAxioms target
  unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "Nat proof compiler: registered model proof contains unsupported axioms {axioms}"
  modifyEnv (LeanToCalculus.artifactCache.addEntry · ⟨decl,`PRA.NatProof,target⟩)
  logInfo m!"Registered checked Nat theorem {decl} → {target}"

elab "pra_inspect_nat " source:ident : command => do
  inspectArtifact `PRA.NatProof (←resolveGlobalConstNoOverload source)

end LeanToPRA.NatProof
