import SourceProofTransport.Lazy.StockLazyUnifiedGuardResume

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedGuardSelector
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedFront (Guard)
open StockLogicalInput23 (GuardBasis GuardKey)
open StockSourceGuardTotal (K)
open StockLazyUnifiedGuardPublish (GuardBody selectedCheck requestHeight variableFormula)
open StockLazyUnifiedGuardPin (ForallPorts pinForall forallLiteralShape)
open StockIndexedCutTree.Full.Lift (annotateTree)

def ForallCap (s : Nat) (a : E) (n : Nat) (raw : CutTree) :=
  {tail : CutTree // raw = .fresh s a n (.allT s a (.p s n) tail)}

/-- Inspect only the two already-authored heads. The untouched audit tail
is carried out of the actual literal, never found by proof search. -/
def forallCap (s : Nat) (a : E) (n : Nat) (raw : CutTree) : Option (ForallCap s a n raw) :=
  match raw with
  | .fresh r u m (.allT v b t tail) => do
      if same : r=s ∧ u=a ∧ m=n ∧ v=s ∧ b=a ∧ t=.p s n then
        pure ⟨tail,by rcases same with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl⟩
      else none
  | _ => none

theorem forallCap_exact (s : Nat) (a : E) (n : Nat) (tail : CutTree) :
    forallCap s a n (.fresh s a n (.allT s a (.p s n) tail)) = some ⟨tail,rfl⟩ := by
  simp [forallCap]

theorem variableReads {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) {key : GuardKey}
    {i : Nat} {T : CutTree}
    (served : g.sealed.serveGuard g.aperture.source K = some (.variable key i,T))
    {s : Nat} {a : E} (all : g.aperture.source.negative = E.all s a) :
    (bracket F)[0]? = some (neg (.all s a)) ∧ (bracket F)[i]? = some (pos (.all s a)) := by
  obtain ⟨negative,positive,_⟩ := StockSourceGuardTotal.actualVariableExact g.aperture served
  simpa only [g.live,all] using And.intro negative positive

/-- A deterministic typed candidate for the actual variable guard.
Exact positive index i and exact negative index zero come from the
served original request, not the annotation tool's first match. -/
def variableCandidate {R : Root} {k : Nat} {F : Frame} (g : Guard R k F)
    (key : GuardKey) (i : Nat) (T : CutTree)
    (served : g.sealed.serveGuard g.aperture.source K = some (.variable key i,T))
    (checked : T.check k (bracket F) = true) : Option (GuardBody g) :=
  match all : g.aperture.source.negative with
  | .all s a =>
    match forallCap s a (bound (bracket F)) T with
    | none => none
    | some f =>
      let hit := variableReads g served all
      let p := StockLazyTerminal.exactRead 0 hit.1
      let q := StockLazyTerminal.exactRead i hit.2
      let core := pinForall p.val.2 q.val.2 (g.owner.source.path++g.aperture.source.relativeGuardPath) f.val
        (f.property ▸ checked)
      let exactCore : ForallPorts k F s a (bound (bracket F)) _ _ p.val.2 q.val.2 T :=
        f.property.symm ▸ core
      some ⟨.variable key i,T,served,exactCore.body,exactCore.body_exact,
        ⟨s,a,_,_,p.val.2,q.val.2,exactCore,p.property,q.property,rfl⟩⟩
  | _ => none

theorem variableLiteralShape {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) {key : GuardKey}
    {i : Nat} {T : CutTree}
    (served : g.sealed.serveGuard g.aperture.source K = some (.variable key i,T))
    (wellF : well k (bracket F) = true)
    {s : Nat} {a : E} (all : g.aperture.source.negative = E.all s a) :
    ∃ tail : CutTree, T = .fresh s a (bound (bracket F)) (.allT s a (.p s (bound (bracket F))) tail) := by
  have hit := (variableReads g served all).1
  let p := StockLazyTerminal.exactRead 0 hit
  have wf := (well_iff.mp wellF) _ p.val.2.mem
  obtain ⟨tail,shape⟩ := forallLiteralShape wf (bracket F)
  obtain ⟨_,_,raw⟩ := StockSourceGuardTotal.actualVariableExact g.aperture served
  simp only [g.live,all] at raw
  exact ⟨StockLogicalBase.embed tail,by rw [raw,shape];rfl⟩

theorem variableTotal {R : Root} {k : Nat} {F : Frame} (g : Guard R k F)
    (key : GuardKey) (i : Nat) (T : CutTree)
    (served : g.sealed.serveGuard g.aperture.source K = some (.variable key i,T))
    (checked : T.check k (bracket F) = true) (wellF : well k (bracket F) = true) :
    ∃ b, variableCandidate g key i T served checked = some b := by
  obtain ⟨s,a,all⟩ := variableFormula g
  obtain ⟨tail,shape⟩ := variableLiteralShape g served wellF all
  cases shape
  unfold variableCandidate
  split
  · rename_i x y exactAll
    have eq : E.all x y = E.all s a := exactAll.symm.trans all
    injection eq with xs ys
    cases xs
    cases ys
    rw [forallCap_exact]
    exact ⟨_,rfl⟩
  · rename_i impossible
    exact False.elim (impossible _ _ all)

/-- Public deterministic guard publication code, with no Classical.choose
and no model-realization input. The served literal and its exact selected
slots remain visible in the result. -/
def chooseGuardBody {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) : Option (GuardBody g) :=
  match served : g.sealed.serveGuard g.aperture.source K with
  | none => none
  | some (fee,T) =>
    if checked : T.check k (bracket F) = true then
      match fee with
      | .variable key i => variableCandidate g key i T served checked
      | .finiteNatKit =>
        let p := annotateTree k F (g.owner.source.path++g.aperture.source.relativeGuardPath) T checked
        some ⟨.finiteNatKit,T,served,p.val,p.property,True.intro⟩
    else none

theorem chooseGuardTotal {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (g : Guard R k F) : ∃ b, chooseGuardBody g = some b := by
  obtain ⟨tariff,T,issued,audit⟩ := StockSourceGuardTotal.available g.aperture hk
  have check := selectedCheck g audit (requestHeight g)
  unfold chooseGuardBody
  split
  · rename_i failed
    rw [issued] at failed
    contradiction
  · rename_i rate raw actual
    have agreement := Option.some.inj (actual.symm.trans issued)
    cases agreement
    rw [dite_eq_left check]
    cases tariff with
    | finiteNatKit => exact ⟨_,rfl⟩
    | «variable» key i => exact variableTotal g key i T actual check (StockLazyUnifiedGuardPublish.Guard.well g)

#print axioms chooseGuardBody
#print axioms chooseGuardTotal
end StockIndexedUnifiedGuardSelector
