import NativeRawForwardBridge
import Lean
open Lean Elab Command

private def declKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def forbidden (n : Name) : Bool :=
  let s := n.toString.toLower
  ["exactplayrankcut", "exactnativealgebrarankcut", "paidhistory", "paid_history", "paid.history"].any
    (fun p => (s.splitOn p).length > 1)

private def scan (e : Environment) (root : Name) : IO Unit := do
  let mut todo : Array (Name × Array Name) := #[(root, #[root])]
  let mut seen : NameHashSet := {}
  let mut missing : Array Name := #[]
  let mut bodyless : Std.HashMap String Nat := {}
  let mut unavailable : Array Name := #[]
  let mut hits : Array (Array Name) := #[]
  let mut axioms : Array Name := #[]
  let mut bodies := 0
  while !todo.isEmpty do
    let (n, path) := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden n then hits := hits.push path
    match e.find? n with
    | none => missing := missing.push n
    | some c =>
      match c.value? (allowOpaque := true) with
      | some _ => bodies := bodies + 1
      | none =>
        let k := declKind c
        bodyless := bodyless.insert k (bodyless[k]?.getD 0 + 1)
        match c with
        | .axiomInfo _ => axioms := axioms.push n
        | .thmInfo _ | .opaqueInfo _ | .defnInfo _ => unavailable := unavailable.push n
        | _ => pure ()
      for d in c.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push (d,path.push d)
  IO.println s!"root={root}\nreachable={seen.size} withBody={bodies} bodyless={bodyless.toList}"
  IO.println s!"missingReferences={missing} unexpectedUnavailableBodies={unavailable}"
  IO.println s!"axioms={axioms}\nforbiddenPaths={hits}"
  if !missing.isEmpty || !unavailable.isEmpty || !hits.isEmpty then
    throw (IO.userError "Dependency audit failure")

theorem auditPositiveCanary : True := True.intro

run_cmd do
  let e ← getEnv
  let root1 := `NativeLongAsk.FinitePlan.Numeric.hRootStock
  let root2 := `NativeLongAsk.FinitePlan.Numeric.rawHistoricalRootStock
  liftIO do
    scan e root1
    scan e root2
    let c := e.find? `auditPositiveCanary
    match c with
    | none => throw (IO.userError "missing canary")
    | some ci =>
      if !ci.getUsedConstantsAsSet.contains `True.intro then
        throw (IO.userError "Positive canary failed")
      IO.println "positive-control: theorem value includes True.intro"
    let historical := e.constants.toList.filter (fun (n, _) => forbidden n)
    IO.println s!"forbidden-named declarations in imported environment={historical.map Prod.fst}"
