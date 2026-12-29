import SourceProofTransport.Source.StockCompNatPlan

/-! Original private syntax planner equations, exposed only as theorem
results (no replacement evaluator or source tape). -/
namespace StockCompNatPreflight
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request nominal)
open StockCompSourceEntrance StockCompGoodRosters StockCompNatDirections
open StockCompCanonicalDirect
open StockNatMatrixCov (Plan)
open StockCompNatPlan (Local goodEq blueprint)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def afterPreflight (r : Request) (a : Fm) (c : Code) : Blueprint :=
  let W := E.plug (w r .nat a) 0 (sh r .nat a)
  ⟨r,w r .nat a,matrix r .nat a,gd r .nat a,spec r .nat a,
    .notF (.all 1 (.neg (sh r .nat a))) (.allT 1 (.neg (sh r .nat a)) (w r .nat a)
      (.notT W (.andF (gd r .nat a) (spec r .nat a) c
        (.literal (StockCanonicalSpec.buildCanonicalSpec 0 (g .nat) (matrix r .nat a) (roof r .nat a))))))⟩

theorem preparePreflight {r : Request} {a : Fm}
    (h : Original r .nat a) (rule : r.rule = .comp .nat a) :
    prepareRequest r = (compImpl(goodCode) r .nat a (matrix r .nat a)
      (w r .nat a) (goodRoof r .nat a)).bind (fun c => some (afterPreflight r a c)) := by
  obtain ⟨out,atLast,role,coord,face,hit⟩ := selected h
  change out.row = neg (E.ex 1 (sh r .nat a)) at face
  change StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex 1 (sh r .nat a))) = true at hit
  have shift := StockCompGroundSourceBridge.matrix_shift (nominal r.scope)
    (StockCompGroundPlug.sealed_nominal r.scope) .nat a
  have plug := (shaped h).2
  have online : (decide (1 < r.context.length ∧ 1 < r.context.length) && well r.context.length r.target) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨h.level,h.level⟩,h.wellRoof⟩
  have reseal : ¬ StockTheoryLeafEnvelope.reserve r.root r.sourcePath ≠ some r := fun ref => ref h.owner
  rw [prepareRequest.eq_1]
  rw [ite_eq_right reseal]
  simp only [rule]
  change (r.ports.getLast?).bind _ = _
  rw [atLast]
  change (if !((decide (1 < r.context.length ∧ 1 < r.context.length)) && well r.context.length r.target) then none else _) = _
  rw [online]
  change (if out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨ out.row ≠ neg (E.ex 1
      (StockCompGroundPlug.shell .nat (g .nat) (StockCompGroundPlug.matLiftAt (nominal r.scope) .nat a))) ∨
        StockSealedRelationTermSelf.atPort r.target out.index
          (neg (E.ex 1 (StockCompGroundPlug.shell .nat (g .nat) (StockCompGroundPlug.matLiftAt (nominal r.scope) .nat a)))) = false ∨
        E.plug (w r .nat a) 0 (StockCompGroundPlug.shell .nat (g .nat) (StockCompGroundPlug.matLiftAt (nominal r.scope) .nat a)) ≠
          .conj (gd r .nat a) (spec r .nat a) then none else _) = _
  rw [shift]
  change (if out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨
      out.row ≠ neg (E.ex 1 (sh r .nat a)) ∨
      StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex 1 (sh r .nat a))) = false ∨
      E.plug (w r .nat a) 0 (sh r .nat a) ≠ .conj (gd r .nat a) (spec r .nat a)
    then none else _) = _
  have clear : ¬ (out.source ≠ .result ∨ out.coordinate ≠ .right 0 ∨
      out.row ≠ neg (E.ex 1 (sh r .nat a)) ∨
      StockSealedRelationTermSelf.atPort r.target out.index (neg (E.ex 1 (sh r .nat a))) = false ∨
      E.plug (w r .nat a) 0 (sh r .nat a) ≠ .conj (gd r .nat a) (spec r .nat a)) := by
    intro bad
    rcases bad with H | H | H | H | H
    · exact H role
    · exact H coord
    · exact H face
    · exact Bool.noConfusion (hit.symm.trans H)
    · exact H plug
  rw [ite_eq_right clear]
  have shiftRaw : form (enter (enter (nominal r.scope) (.set .nat)) .nat)
      (a.lift (.set .nat) 0) = matrix r .nat a := shift
  rw [shiftRaw]
  rfl

theorem prepareEq {r : Request} {a : Fm} {p q : Plan} {P Q : Tree}
    (h : Original r .nat a) (rule : r.rule = .comp .nat a)
    (L : Local r a false p P) (R : Local r a true q Q) :
    prepareRequest r = some (blueprint r a p q) := by
  rw [preparePreflight h rule,goodEq L R]
  rfl

end StockCompNatPreflight
