import GuardedSequentEditor.Occurrence.Envelope
import SourceProofTransport.Source.StockCanonicalSpec
import SourceProofTransport.Source.StockPALeavesSymbolicSix
import SourceProofTransport.Source.StockCanonicalArcAll

/-! Unrun initial proof-only leaf kits: six PA tags plus the exact canonical
Nat/Bot Comp fixture. No inferred generic Comp, Ext, Ind or Eq kit. -/
namespace StockTheoryLeafInitial
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope

def botImp (g w u v : E) : Tree :=
  StockCanonicalSpec.impF (.ap w u) (.ap w v)
    (.betaT 0 (.conj g .bot) u (.andT (E.plug u 0 g) .bot .bot))

/-- Both exact related-pair directions close from the actual incoming
positive canonical member: BetaT, AndT, then the exposed positive Bot.
No arbitrary predicate Guard proof is supplied by the Spec library. -/
def goodBot (g w good : E) (C : Br) : Option Tree := do
  let .all s a := good | none
  let i := bound C
  let u := E.p s i
  let sub := E.plug u 0 a
  let .all t b := sub | none
  let j := bound (neg sub :: C)
  let v := E.p t j
  let .neg (.conj rel (.neg (.conj f r))) := E.plug v 0 b | none
  if s = 0 ∧ t = 0 ∧ f = .arr (.ap w u) (.ap w v) ∧ r = .arr (.ap w v) (.ap w u) then
    some (.fresh s a i (.fresh t b j
      (StockCanonicalSpec.impF rel (.conj f r)
        (.andF f r (botImp g w u v) (botImp g w v u)))))
  else none

def botComp (r : Request) : Option Tree := do
  if r.rule ≠ .comp .nat .bot then none
  else
    let ν := nominal r.scope
    let θ := form ν (compFormula .nat .bot)
    let g := E.guard .nat (.slot 0)
    let w := StockCanonicalSpec.witness 0 g .bot
    let .neg (.all s (.neg a)) := θ | none
    let pair := E.plug w 0 a
    let .conj good spe := pair | none
    let U := E.all s (.neg a)
    let C := neg pair :: pos (.neg pair) :: pos U :: r.target
    let gp ← goodBot g w good (neg good :: C)
    if spe = StockCanonicalSpec.canonicalSpec 0 g .bot then
      let sp := StockCanonicalSpec.buildCanonicalSpec 0 g .bot C
      some (.notF U (.allT s (.neg a) w (.notT pair (.andF good spe gp sp))))
    else none

def initial : Kit := fun r =>
  match r.rule with
  | .pa ax => some ⟨r,StockLogicalBase.embed (StockPALeavesSymbolicSix.kit r.target ax)⟩
  | .comp .nat .bot => (botComp r).map fun t => ⟨r,StockLogicalBase.embed t⟩
  | _ => none

def install (R : Root) (path : Site) (kit : Kit) : Option Reply := do
  let s ← «seal» R path
  construct s kit

def allPA : List PAAxiom := [.succNeZero,.succInj,.addZero,.addSucc,.mulZero,.mulSucc]

def candidatePA (ax : PAAxiom) : Bool := Id.run do
  let R : Root := ⟨Ctx.empty 2,.pa ax⟩
  let some a := install R [] initial | return false
  return validate R [] [] a.proof initial a.request

def candidateComp : Bool := Id.run do
  let R : Root := ⟨Ctx.empty 2,.comp .nat .bot⟩
  let some a := install R [] initial | return false
  return validate R [] [] a.proof initial a.request &&
    decide (((botComp a.request).map StockPALeavesSymbolicThree.tally) = some (92,1))

/-- Same literal original EqSubst operands and same printed signed formulas.
The exact equality-vs-subject source positions do not coalesce. No EqSubst
implementation is invoked by this check. -/
def samePrintEqPorts : Bool := Id.run do
  let u := Tm.num .zero
  let p := Pf.eqSubst .nat u u (Fm.eqN (.var 0) .zero)
  let R : Root := ⟨Ctx.empty 2,p⟩
  let some r := reserve R [] | return false
  let [e,h,out] := r.ports | return false
  return decide (e.row = h.row ∧ e.coordinate = .left 0 ∧ h.coordinate = .left 1 ∧
    e.index = 0 ∧ h.index = 1 ∧ e.source = .equalityInput ∧ h.source = .subjectInput ∧
    out.coordinate = .right 0 ∧ out.index = 2) && (initial r).isNone

/-- A real pair of authored leaves, same goal and literal proof, different
source and target path; changing only the sealed identity is refused. -/
def authenticPAtwins : Bool := Id.run do
  let p := Pf.pa .succNeZero
  let R : Root := ⟨Ctx.empty 2,.andR p p⟩
  let some l := install R [0] initial | return false
  let some r := install R [1] initial | return false
  return decide (l.proof = r.proof ∧ l.request.target = r.request.target) &&
    validate R [0] [0,0] l.proof initial l.request &&
    validate R [1] [1,0] r.proof initial r.request &&
    !(validate R [0] [0,0] l.proof initial r.request) &&
    (install R [0] (fun _ => some r)).isNone

def suppliesNothingElse : Bool :=
  let c := Ctx.empty 2
  ([.comp .nat (.neg .bot),.ext .nat,.ind .bot,.eqRefl .nat (.num .zero)] : List Pf).all
    fun p => (reserve ⟨c,p⟩ []).isSome && (install ⟨c,p⟩ [] initial).isNone

#guard allPA.all candidatePA
#guard candidateComp
#guard samePrintEqPorts
#guard authenticPAtwins
#guard suppliesNothingElse

end StockTheoryLeafInitial
