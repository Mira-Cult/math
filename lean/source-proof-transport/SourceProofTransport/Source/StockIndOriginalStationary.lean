import SourceProofTransport.Source.StockIndMemberSourceFields
import SourceProofTransport.Source.StockIndOuterShell

/-! Concrete original R(n) stationary pieces. Their audits are
independent of, and strictly smaller than, the final material output. -/
set_option maxHeartbeats 65000
set_option pp.maxSteps 380
namespace StockIndOriginalStationary
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request nominal)
open StockIndMatrixEnvelope StockIndCovFrameWitness StockIndPrepareTotal StockGroundTarget
open StockIndOuterShell
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix (stepRaw rightT)

theorem pinnedBlueprint (r : Request) (φ : Fm) (rule : r.rule = .ind φ)
    (original : r.originalSequent = ⟨[],[indFormula φ]⟩)
    (source : infer r.context (.ind φ) = some r.originalSequent)
    (roof : r.target = StockNominalShells.bracket (nominal r.scope) r.context r.originalSequent) (T : Tree)
    (hs : let ν := nominal r.scope; let P := form (enter ν .nat) φ;
      let S := form (enter ν .nat) φ.substSucc; let Z := form ν (φ.subst .nat 0 (.num .zero));
      stepCase ν P S (neg (E.induct (.abs 0 (WBody P)))::invRoof r P S Z) = some T) :
    let P := form (enter (nominal r.scope) .nat) φ
    let S := form (enter (nominal r.scope) .nat) φ.substSucc
    let Z := form (nominal r.scope) (φ.subst .nat 0 (.num .zero))
    prepare r = some (blueprint r φ P S Z T) := by
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  let W := E.abs 0 (WBody P)
  let C := neg (E.induct W)::invRoof r P S Z
  have base : instBody P .zero = Z := groundBase ν (groundNominal r) φ
  have exactStep : stepCase ν P S C = some T := hs
  have hk := blueprintHeaders r φ P S Z T r.context.length
  have originalSource : infer r.context (.ind φ) = some ⟨[],[indFormula φ]⟩ := source.trans (congrArg some original)
  have originalRoof : r.target = StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩ :=
    roof.trans (congrArg (StockNominalShells.bracket ν r.context) original)
  have valid : ¬ (r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩) := by
    simp [original,originalSource,originalRoof]
  unfold prepare
  rw [rule]
  change (if r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩
    then none else
    if instBody P .zero ≠ Z then none else
    (stepCase ν P S C).bind (fun T =>
      if decide ((blueprint r φ P S Z T).holes.length = 2) &&
        (blueprint r φ P S Z T).holes.all (fun h => h.work.valid r.context.length)
      then some (blueprint r φ P S Z T) else none)) = some (blueprint r φ P S Z T)
  simp only [ite_eq_right valid,base,ite_eq_right (show ¬ Z ≠ Z from fun h => h rfl),
    exactStep,Option.bind,hk.1,hk.2,decide_true,Bool.and_true,ite_true]


namespace Original
open StockIndMemberSourceFields (sealed phi nu L S Z)
def r : Request := sealed.request
def stepRoot : Br := neg (.induct (W L))::invRoof r L S Z
theorem stepExists : (stepCase nu L S stepRoot).isSome = true :=
  stepSome nu (groundNominal r) phi stepRoot
def t : Tree := (stepCase nu L S stepRoot).get stepExists
theorem stepSelected : stepCase nu L S stepRoot = some t := Option.eq_some_of_isSome stepExists
theorem stepAudit : t.check r.context.length stepRoot = true := by decide
theorem typedW : OK r.context.length [] (W L) (.obj 1) := OK.ofCheck (by decide)
theorem src : neg (.arr Z (.arr (Step L S) (Goal L))) ∈ r.target := by decide
theorem roofOK : well r.context.length r.target = true := by decide

theorem prepared : StockIndMatrixEnvelope.prepare r = some (blueprint r phi L S Z t) :=
  pinnedBlueprint r phi rfl rfl (by decide) rfl t stepSelected

def packed : Prepared sealed.request := ⟨blueprint r phi L S Z t,prepared⟩

theorem yesOK : (yes r L S Z).check r.context.length
    (rightT (Guard L) (callA r L S Z) (StockIndOuterShell.V r L S Z)) = true := by
  let C := rightT (Guard L) (callA r L S Z) (StockIndOuterShell.V r L S Z)
  let a := sample r L S Z
  let n := na r L S Z
  let p := pa r L S Z
  let D := pos n::pos p::pos (.conj n p)::C
  have ty : OK r.context.length [] p .fm := OK.ofCheck (by decide)
  have posP : pos p ∈ D := List.Mem.tail _ (List.Mem.head _)
  have negP : neg p ∈ D := by
    unfold D C StockIndOuterShell.V H rightT rightF
    simp only [List.cons_append,List.nil_append]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have ident := StockCanonicalSpec.identity_check ty posP negP
  have mem : pos (.ap (W L) a) ∈ C := List.Mem.head _
  have branch : (Tree.andT n p (StockCanonicalSpec.identity p D)).check r.context.length
      (pos (.conj n p)::C) = true :=
    StockLocalNumberCheck.andTChecked (List.Mem.head _) ident
  have opened : E.plug a 0 (WBody L) = .conj n p :=
    StockIndDirectionShell.opens L a trivial
  change (decide (pos (.ap (W L) a) ∈ C) &&
    (Tree.andT n p (StockCanonicalSpec.identity p D)).check r.context.length
    (pos (E.plug a 0 (WBody L))::C)) = true
  simp only [opened,decide_eq_true mem,branch,Bool.and_self]

end Original
end StockIndOriginalStationary
