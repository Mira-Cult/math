import LeanToPRA.NatProof
import PRALogic.Compact
import PRALogic.CompactReduction
import PRALogic.CompactInstantiation
import PRALogic.CompactLogic
import PRALogic.CompactArithmetic
set_option autoImplicit false
namespace LeanToPRA.NatCertificate
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.PRA.Object.Certificates.Compact
open Lean Meta Elab Command Term

register_option pra.compactFuel : Nat := {
  defValue := 24
  descr := "Bound for local original PR computation and hypothesis rewriting during compact proof emission" }


/-- Constructive proof fragment; proof rows are emitted bottom-up. -/
def reflRow (g : List Fm) (t : Tm) : Builder Nat := emitRow (.refl g t) []
def symmRow (g : List Fm) (t u : Tm) (p : Builder Nat) : Builder Nat := do
  let i←p
  emitRow (.symm g t u) [i]
def transRow (g : List Fm) (t u v : Tm) (p q : Builder Nat) : Builder Nat := do
  let i←p;let j←q
  emitRow (.trans g t u v) [i,j]

/-- A contextual equality uses the selected premise at changed occurrences
and reflexivity at unchanged ones. An incompatible syntax pair emits an
invalid local row, which the independent checker necessarily rejects. -/
def congrFrom (g : List Fm) (a b : Tm) (p : Nat) : Tm → Tm → Builder Nat
  | t,u => if tmEq t u then reflRow g t
    else if tmEq t a && tmEq u b then pure p
    else match t,u with
      | @Tm.op n f ts,@Tm.op m f2 us =>
        if h:n=m then
          if prEq f (h.symm ▸ f2) then do
            let vs : Fin n → Tm := fun i=>us (h ▸ i)
            let refs ← (List.ofFn (fun i=>congrFrom g a b p (ts i) (vs i))).mapM id
            emitRow (.cong g f ts vs) refs
          else emitRow (.trans g t t u) []
        else emitRow (.trans g t t u) []
      | _,_=>emitRow (.trans g t t u) []
termination_by structural t _ => t

def congrRow (g : List Fm) (a b t u : Tm) (p : Builder Nat) : Builder Nat := do
  let i←p
  congrFrom g a b i t u

/-- Transport an actual recursively compiled equation across locally
certifiable equalities of its two endpoints. The emitted proof uses original
transitivity/symmetry and original computation rules, not host Eq.mp. -/
def transportEqRow (g : List Fm) (fuel : Nat) (t u a b : Tm)
    (prem : Builder Nat) : Builder Nat := do
  let p←prem
  let l←proveComputation g fuel t a
  let r←proveComputation g fuel b u
  let q←emitRow (.trans g t a b) [l,p]
  emitRow (.trans g t b u) [q,r]

def inductionRow (g : List Fm) (p : Fm) (t : Tm) (k : Nat)
    (base step : Builder Nat) : Builder Nat := do
  let b←base
  let s←step
  emitRow (.induction g p t k) [b,s]

/-- The decision procedure's materialized token acceptance yields actual
constructive table data, not just an existential derivability statement. -/
def checkedTokens (ts : List Nat) (j : Judgment) (h : tokenCheckFor ts j=true) :
    CheckedPacked j := by
  unfold tokenCheckFor at h
  cases e:decodeTokens ts with
  | none=>simp [e] at h
  | some t=>
    rw [e] at h
    change (match t.decode with | none=>false | some (_,q)=>t.check && judgmentEq q j)=true at h
    cases d:t.decode with
    | none=>simp [d] at h
    | some q=>
      rcases q with ⟨rs,j'⟩
      rw [d,Bool.and_eq_true,judgmentEqExact] at h
      exact ⟨t,h.1,fun rs' q' he=>by
        rw [d,Option.some.injEq,Prod.mk.injEq] at he
        exact he.2.symm.trans h.2⟩

private def endpoints (p : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnf (←inferType p)
  unless ty.getAppFn.isConstOf ``Eq do
    throwError "Compact PRA: expected an equality proof"
  let args := ty.getAppArgs
  pure (args[1]!,args[2]!)

private def fmSyntax (xs : Array Expr) (e : Expr) : TermElabM (TSyntax `term) := do
  pure ⟨(←exprToSyntax (←LeanToPRA.quoteFm xs e)).raw⟩

private def tmSyntax (xs : Array Expr) (e : Expr) : TermElabM (TSyntax `term) := do
  let t ← LeanToPRA.quoteTm xs e
  pure ⟨(←exprToSyntax t).raw⟩

/-- Scope-sensitive producer cache. Every cached entry is an actual Lean
proof expression with precisely the active model variable and premise
mapping; its builder row handle is emitted once. -/
structure RecipeEntry where
  vars : Array Expr
  context : Array Expr
  proof : Expr
  name : TSyntax `ident
  recipe : TSyntax `term

structure RecipeKey where
  vars : Array Expr
  context : Array Expr
  proof : Expr
  deriving BEq, Hashable

structure RecipeState where
  memo : Std.HashMap RecipeKey Nat := {}
  entries : Array RecipeEntry := #[]
  visits : Nat := 0
  hits : Nat := 0

private abbrev RecipeM := StateT RecipeState TermElabM

private partial def proofRows (xs : Array Expr) (proof : Expr)
    (ctx : Array Expr := #[]) : RecipeM (TSyntax `term) := do
  let proof:=proof.headBeta
  modify fun st=>{st with visits:=st.visits+1}
  if let .letE _ _ value body _ := proof then
    return ← proofRows xs (body.instantiate1 value) ctx
  let key : RecipeKey := ⟨xs,ctx,proof⟩
  let state←get
  if let some i:=state.memo.get? key then
    let some e:=state.entries[i]? | throwError "Invalid compact producer cache entry"
    modify fun st=>{st with hits:=st.hits+1}
    return ← `(pure $(e.name))
  let build : RecipeM (TSyntax `term) := do
    let gfs ← ctx.toList.reverse.mapM (fun h=>do
      let f ← LeanToPRA.quoteFm xs (←inferType h)
      exprToSyntax f)
    let gs := gfs.toArray
    let g ← `(([$gs,*] : List Fm))
    let fuel := quote (pra.compactFuel.get (←getOptions))
    if ctx.contains proof then
      let p ← exprToSyntax (←LeanToPRA.quoteFm xs (←inferType proof))
      return ← `(emitRow (.hyp $g $p) [])
    /- A proof-valued application is compiled as a sequence of literal
       implication eliminations, preserving the original local assumptions. -/
    let applyPremises (initial : TSyntax `term) (fn : Expr) (args : Array Expr) : RecipeM (TSyntax `term) := do
      let mut action:=initial
      let mut current:=fn
      for arg in args do
        let p←fmSyntax xs (←inferType arg)
        current:=mkApp current arg
        let q←fmSyntax xs (←inferType current)
        let h←proofRows xs arg ctx
        action←`(do let f←($action);let a←($h);useImp $g $p $q f a)
      return action
    if let .lam name ty body _:=proof then
      let p←fmSyntax xs ty
      let (q,h)←withLocalDeclD name ty fun x=>do
        let e:=body.instantiate1 x
        let q←fmSyntax xs (←inferType e)
        let h←proofRows xs e (ctx.push x)
        pure (q,h)
      return ← `(do let a←($h);emitRow (.impI $g $p $q) [a])
    if ctx.contains proof.getAppFn then
      let root←proofRows xs proof.getAppFn ctx
      return ← applyPremises root proof.getAppFn proof.getAppArgs
    let all:=proof.getAppArgs
    if (proof.getAppFn.isConstOf ``And.left || proof.getAppFn.isConstOf ``And.right) && all.size>3 then
      let head:=mkAppN proof.getAppFn (all.extract 0 3)
      let root←proofRows xs head ctx
      return ← applyPremises root head (all.extract 3 all.size)
    if let .proj ..:=proof.getAppFn then
      if !all.isEmpty then
        let root←proofRows xs proof.getAppFn ctx
        return ← applyPremises root proof.getAppFn all
    if let .proj name i prem := proof then
      unless name==``And do throwError "Compact PRA: unsupported proof projection"
      let ty←inferType prem
      let as:=ty.getAppArgs
      let p←fmSyntax xs as[0]!
      let q←fmSyntax xs as[1]!
      let h←proofRows xs prem ctx
      if i==0 then return ← `(do let a←($h);andLeftHandle $g $p $q a)
      else if i==1 then return ← `(do let a←($h);andRightHandle $g $p $q a)
      else throwError "Compact PRA: noncanonical conjunction projection"
    let args := proof.getAppArgs
    match proof.getAppFn.constName? with
    | some ``And.intro =>
      let l:=args[args.size-2]!
      let r:=args.back!
      let p←fmSyntax xs (←inferType l)
      let q←fmSyntax xs (←inferType r)
      let h←proofRows xs l ctx
      let k←proofRows xs r ctx
      `(do let a←($h);let b←($k);andIntroHandle $g $p $q a b)
    | some ``And.left | some ``And.right =>
      let prem:=args.back!
      let ty←inferType prem
      let as:=ty.getAppArgs
      let p←fmSyntax xs as[0]!
      let q←fmSyntax xs as[1]!
      let h←proofRows xs prem ctx
      if proof.getAppFn.isConstOf ``And.left then
        `(do let a←($h);andLeftHandle $g $p $q a)
      else `(do let a←($h);andRightHandle $g $p $q a)
    | some ``Or.inl | some ``Or.inr =>
      let ty←inferType proof
      let as:=ty.getAppArgs
      let p←fmSyntax xs as[0]!
      let q←fmSyntax xs as[1]!
      let h←proofRows xs args.back! ctx
      if proof.getAppFn.isConstOf ``Or.inl then
        `(do let a←($h);orLeftHandle $g $p $q a)
      else `(do let a←($h);orRightHandle $g $p $q a)
    | some ``Or.elim =>
      let prem:=args[args.size-3]!
      let ty←inferType prem
      let as:=ty.getAppArgs
      let p←fmSyntax xs as[0]!
      let q←fmSyntax xs as[1]!
      let r←fmSyntax xs (←inferType proof)
      let h←proofRows xs prem ctx
      let l←withLocalDeclD `left as[0]! fun x=>
        proofRows xs ((mkApp args[args.size-2]! x).headBeta) (ctx.push x)
      let k←withLocalDeclD `right as[1]! fun x=>
        proofRows xs ((mkApp args.back! x).headBeta) (ctx.push x)
      `(do let a←($h);let b←($l);let c←($k);orElimHandle $g $p $q $r a b c)
    | some ``False.elim =>
      let p←fmSyntax xs (←inferType proof)
      let h←proofRows xs args.back! ctx
      `(do let a←($h);emitRow (.falseE $g $p) [a])
    | some ``Eq.refl | some ``rfl =>
      let (t,_) ← endpoints proof
      let t ← tmSyntax xs t
      `(reflRow $g $t)
    | some ``Eq.symm =>
      let prem := args.back!
      let (t,u) ← endpoints prem
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      let p ← proofRows xs prem ctx
      `(symmRow $g $t $u $p)
    | some ``Eq.trans =>
      let a := args[args.size-2]!
      let b := args.back!
      let (t,u) ← endpoints a
      let (_,v) ← endpoints b
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      let v ← tmSyntax xs v
      let p ← proofRows xs a ctx
      let q ← proofRows xs b ctx
      `(transRow $g $t $u $v $p $q)
    | some ``congrArg =>
      let prem := args.back!
      let (a,b) ← endpoints prem
      let (t,u) ← endpoints proof
      let a ← tmSyntax xs a
      let b ← tmSyntax xs b
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      let p ← proofRows xs prem ctx
      `(congrRow $g $a $b $t $u $p)
    | some ``Aperture.PRA.Model.induction =>
      let motive := args[args.size-5]!
      let m ← inferType args.back!
      let body ← withLocalDeclD `z m fun z =>
        LeanToPRA.quoteFm (#[z]++xs) ((mkApp motive z).headBeta)
      let p ← exprToSyntax body
      let t ← tmSyntax xs args.back!
      let checkpoint←get
      try
        let baseExpr := args[args.size-3]!
        let stepExpr := args[args.size-2]!
        let base ← proofRows xs baseExpr ctx
        let k := xs.size+1
        let step ← withLocalDeclD `i m fun i =>
          withLocalDeclD `ih ((mkApp motive i).headBeta) fun h =>
            proofRows (xs.push (mkConst ``Nat.zero) |>.push i)
              ((mkAppN stepExpr #[i,h]).headBeta) (ctx.push h)
        logInfo "Compact PRA: recursively compiled actual induction premises"
        `(inductionRow $g $p $t $(quote k) $base $step)
      catch _ =>
        set checkpoint
        logInfo "Compact PRA: local equational induction compilation fallback"
        `(computeInduction $g $fuel $p $t)
    | some ``Aperture.PRA.addZero | some ``Aperture.PRA.addSucc
    | some ``Aperture.PRA.addComm | some ``Aperture.PRA.addAssoc =>
      let (name,arity) : Name × Nat := match proof.getAppFn.constName? with
        | some ``Aperture.PRA.addZero => (``leftZeroTable,1)
        | some ``Aperture.PRA.addSucc => (``leftSuccTable,2)
        | some ``Aperture.PRA.addComm => (``addCommTable,2)
        | _ => (``addAssocTable,3)
      let table := mkIdent name
      let as : Array (TSyntax `term) ← (args.extract (args.size-arity) args.size).mapM (fun e=>tmSyntax xs e)
      let p ← fmSyntax xs (←inferType proof)
      `(arithmeticFromTable $g $table [$as,*] $p)
    | some ``Aperture.PRA.addZ | some ``Aperture.PRA.addS
    | some ``Aperture.PRA.subZ | some ``Aperture.PRA.subS
    | some ``Aperture.PRA.predZ | some ``Aperture.PRA.predS =>
      let (t,u) ← endpoints proof
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      `(proveComputation $g $fuel $t $u)
    | some ``Eq.mpr | some ``Eq.mp =>
      let prem := args.back!
      let (a,b) ← endpoints prem
      let (t,u) ← endpoints proof
      let a ← tmSyntax xs a
      let b ← tmSyntax xs b
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      let p ← proofRows xs prem ctx
      `(transportEqRow $g $fuel $t $u $a $b $p)
    | some ``of_eq_true =>
      let (t,u) ← endpoints proof
      let t ← tmSyntax xs t
      let u ← tmSyntax xs u
      `(proveComputation $g $fuel $t $u)
    | some ``id => proofRows xs args.back! ctx
    | some n =>
      let entries := LeanToCalculus.artifactCache.getState (←getEnv)
      let some a := entries.find? (fun a=>a.backend==`PRA.NatCertificate && a.source.appendAfter "_nat_model"==n) |
        throwError "Compact PRA: no constructive row compiler for dependency {n}"
      let mut count:=3
      for arg in args.extract 3 args.size do
        if ←isDefEq (←inferType arg) args[0]! then count:=count+1
        else break
      let ts : Array (TSyntax `term) ← (args.extract 3 count).mapM (fun e=>do tmSyntax xs e)
      let cert := mkIdent a.target
      let fn:=mkAppN proof.getAppFn (args.extract 0 count)
      let q←fmSyntax xs (←inferType fn)
      let base←`(do
        match ←instantiateRoot ($cert).table [$ts,*] with
        | some i=>if List.isEmpty $g then pure i else emitRow (.weaken [] $g $q) [i]
        | none=>emitRow (.trans $g .zero .zero .zero) [])
      applyPremises base fn (args.extract count args.size)
    | none => throwError "Compact PRA: unsupported proof expression {proof}"
  let recipe←build
  let st←get
  let name:=mkIdent (Name.mkSimple s!"row{st.entries.size}")
  set {st with memo:=st.memo.insert key st.entries.size,entries:=st.entries.push ⟨xs,ctx,proof,name,recipe⟩}
  `(pure $name)

/-- The output is a sequential do-block with one local row handle per
distinct inspected proof expression in its active scope. Earlier handles
are referenced by name rather than re-running their recipes. -/
private def assembleRecipe (root : TSyntax `term) (st : RecipeState) :
    TermElabM (TSyntax `term) := do
  let mut body:=root
  for e in st.entries.toList.reverse do
    body ← `(do let $(e.name) ← ($(e.recipe)); ($body))
  pure body

/-- Evaluation is an untrusted compiler implementation. The resulting
literal tokens are accepted only by the ordinary kernel-checked theorem
below. Using eval for data does not introduce a native-decide axiom. -/
private unsafe def emitTokensImpl (e : Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) e
@[implemented_by emitTokensImpl]
opaque emitTokens (e : Expr) : MetaM (List Nat)

/-- Materialize untrusted generated token data and check it against an
independently provided exact target judgment. Shared by constructive
frontends. -/
def emitCertificate (decl : Name) (j : TSyntax `term) (stream : List Nat) :
    CommandElabM Name := do
  let ts := decl.appendAfter "_nat_tokens"
  let tsName := mkIdent ((Name.str .anonymous "_root_") ++ ts)
  let tok := quote stream
  elabCommand (← `(def $tsName : List Nat := $tok))
  let tsId := mkIdent ts
  let check := decl.appendAfter "_nat_accepted"
  let checkName := mkIdent ((Name.str .anonymous "_root_") ++ check)
  elabCommand (← `(theorem $checkName : tokenCheckFor $tsId $j = true := by rw [←tokenCheckForFast_eq]; decide))
  let artifact := decl.appendAfter "_nat_certificate"
  let name := mkIdent ((Name.str .anonymous "_root_") ++ artifact)
  let checkId := mkIdent check
  elabCommand (← `(def $name : CheckedPacked $j := checkedTokens $tsId $j $checkId))
  if (←get).messages.hasErrors then
    throwError "Compact PRA: compiler output failed the literal target checker"
  let axioms ← Lean.collectAxioms artifact
  unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "Compact PRA: unsupported proof axioms {axioms}"
  logInfo m!"Nat proof → constructive compact certificate {artifact}; {stream.length} tokens"
  pure artifact

private def compileArtifact (decl : Name) : CommandElabM Name := do
  let target := decl.appendAfter "_nat_pra"
  let targetId := mkIdent target
  let model := decl.appendAfter "_nat_model"
  let j ← `((⟨[],($targetId).formula⟩ : Judgment))
  let start ← IO.monoNanosNow
  let stream ← liftTermElabM do
    let recipe ← do
      let ci ← getConstInfo model
      let some body := ci.value? (allowOpaque:=true) |
        throwError "Compact PRA: model proof body unavailable"
      forallTelescope ci.type fun bs _ => do
        let mut count:=3
        for x in bs.extract 3 bs.size do
          if ←isDefEq (←inferType x) bs[0]! then count:=count+1
          else break
        let original←mkLambdaFVars (bs.extract count bs.size) ((mkAppN body bs).headBeta)
        let (root,st)←(proofRows (bs.extract 3 count) original).run {}
        logInfo m!"Compact producer: {st.visits} expression visits, {st.hits} memo hits, {st.entries.size} distinct recipes"
        assembleRecipe root st
    let e ← elabTerm (← `(encodePacked (produce $recipe $j))) (some (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))
    synthesizeSyntheticMVarsNoPostponing
    emitTokens (←instantiateMVars e)
  let materialized ← IO.monoNanosNow
  let out ← emitCertificate decl j stream
  let checked ← IO.monoNanosNow
  logInfo m!"Compact producer ns={materialized-start}; materialized kernel check ns={checked-materialized}"
  pure out

def backend : LeanToCalculus.Backend where
  name := `PRA.NatCertificate
  compile := compileArtifact

elab "pra_compile_nat_certificate " source:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let start ← IO.monoNanosNow
  let _ ← LeanToCalculus.runWith LeanToPRA.NatProof.backend decl LeanToPRA.NatProof.selectProof
  let model ← IO.monoNanosNow
  logInfo m!"Nat proof/model compilation ns={model-start}"
  let _ ← LeanToCalculus.runWith backend decl LeanToPRA.NatProof.selectProof

end LeanToPRA.NatCertificate
