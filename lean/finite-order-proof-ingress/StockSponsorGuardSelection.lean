import StockSponsorGuardQuote
/-!
**Search terms** · guard literal equality | exact pinned annotation |
genuine guard request | finite witness selection | unmodified issued tariff
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockLogicalInput23 (GuardKey GuardRequest GuardBasis variableKey keyIndex guardKeys provideGuard)
open StockLazyUnifiedFront (Guard)
open StockSourceGuardTotal (K)
open StockLazyUnifiedGuardPublish (GuardBody variableFormula)
open StockIndexedUnifiedGuardSelector (chooseGuardBody variableCandidate)
open StockTheoryLeafEnvelope (nominal Binder)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (prepareNumber)
open RichGentzen.Internal (CutTree)

namespace Port
open StockIndexedUnifiedGuardSelector (forallCap_exact variableReads)
open StockLazyUnifiedGuardPin (pinForall ForallPorts forallLiteralShape)
open StockLazyLogicalPlan (SealedHead)

theorem pinned {s : Nat} {a : E} {n : Nat} {r v : Role}
    (p : Read F r (neg (.all s a))) (q : Read F v (pos (.all s a)))
    (site : List Nat) (t : Tree)
    (ok : (CutTree.fresh s a n (.allT s a (.p s n) (embed t))).check k (rows F) = true)
    (hp : p.slot = 0) :
    literal (pinForall p q site (embed t) ok).body =
      pin q.slot (rows F) (.fresh s a n (.allT s a (.p s n) t)) := by
  unfold pinForall ForallPorts.body
  dsimp only
  erw [literal,literal,literal_eq,hp]
  rfl

theorem chosen_variable {g : Guard R k F} {key : GuardKey} {i : Nat} {T : CutTree}
    (served : g.sealed.serveGuard g.aperture.source StockSourceGuardTotal.K = some (.variable key i,T))
    (ok : T.check k (rows F) = true) {b : GuardBody g}
    (issued : variableCandidate g key i T served ok = some b) :
    literal b.body =
      pin i (rows F) (StockCanonicalSpec.identity g.aperture.source.negative (rows F)) := by
  obtain ⟨s,a,all⟩ := variableFormula g
  have hit := (variableReads g served all).1
  let r := StockLazyTerminal.exactRead 0 hit
  have wf := (well_iff.mp (StockLazyUnifiedGuardPublish.Guard.well g)) _ r.val.2.mem
  obtain ⟨tail,shape⟩ := forallLiteralShape wf (rows F)
  obtain ⟨_,_,raw⟩ := StockSourceGuardTotal.actualVariableExact g.aperture served
  simp only [g.live,all,shape] at raw
  rw [embed,embed] at raw
  subst T
  unfold variableCandidate at issued
  split at issued
  · rename_i j a' e
    have eq := e.symm.trans all
    cases eq
    rw [forallCap_exact] at issued
    cases Option.some.inj issued
    conv => rhs; rw [all,shape]
    let pq := StockLazyTerminal.exactRead i (variableReads g served all).2
    have eq := pinned r.val.2 pq.val.2
      (g.owner.source.path++g.aperture.source.relativeGuardPath) tail ok r.property
    rw [pq.property] at eq
    exact eq
  · rename_i never
    exact False.elim (never s a all)

theorem finite_source {p : GuardRequest} {T : CutTree}
    (ok : provideGuard StockSourceGuardTotal.K p = some (.finiteNatKit,T)) :
    variableKey p.witness = none ∧
    ∃ t : Tree, T = embed t ∧ numericPlan (prior p) p.context p.witness p.prefixLen p.goal =
      fromTree t p.goal := by
  cases w : variableKey p.witness with
  | some k =>
    simp only [provideGuard,w,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,fall⟩ := ok
    split at fall
    case isFalse => contradiction
    split at fall <;> simp at fall
  | none =>
    refine ⟨rfl,?_⟩
    simp only [provideGuard,w] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨y,kit,h⟩ := ok
      split at h
      case isFalse => contradiction
      cases Option.some.inj h
      unfold StockSourceGuardTotal.K StockTheoryNatCovKits.knownNumbers at kit
      simp only [w,Option.isSome_none,Bool.false_eq_true,ite_false] at kit
      cases wt : p.witness with
      | setVar => simp [wt] at kit
      | num d =>
        rw [wt] at kit
        simp only at kit
        split at kit
        case isTrue => contradiction
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at kit
        obtain ⟨t,hit,reply⟩ := kit
        have eq : embed t = T := Option.some.inj reply
        subst T
        refine ⟨t,rfl,?_⟩
        simp only [numericPlan,prior,Scope.trace_eq,digit,Numerals.prepared hit]
    · contradiction

theorem guard_exact {g : Guard R k F} {b : GuardBody g}
    (issued : chooseGuardBody g = some b) : literal b.body = request g.aperture.source := by
  have roof : rows F = g.aperture.source.goal := (congrArg rows g.live.symm).trans g.aperture.exactRoof
  unfold chooseGuardBody at issued
  split at issued
  case h_1 => contradiction
  rename_i tariff T served
  have selected : provideGuard StockSourceGuardTotal.K g.aperture.source = some (tariff,T) := by
    simpa [SealedHead.serveGuard,SealedHead.admitGuard,g.aperture.original] using served
  split at issued
  case isFalse => contradiction
  rename_i checked
  cases tariff with
  | «variable» key i =>
    obtain ⟨_,_,var,j,coordEq,eq⟩ := StockSourceGuardTotal.provide_variable_exact selected
    have h := chosen_variable served checked issued
    rw [h,roof]
    simp only [request,quote,var,Option.isSome_some,ite_true,variablePlan,Option.getD,
      located coordEq,eq]
  | finiteNatKit =>
    obtain ⟨w,t,raw,eq⟩ := finite_source selected
    subst T
    cases Option.some.inj issued
    simp only [request,quote,w,Option.isSome_none,Bool.false_eq_true,ite_false,eq]
    rw [literal_eq,roof]

theorem selected (hk : 1 < k) (g : Guard R k F) :
    literal (guardBody hk g).body = request g.aperture.source :=
  guard_exact (guard_eq hk g)

#print axioms selected
end Port
end StockSponsor.Static
