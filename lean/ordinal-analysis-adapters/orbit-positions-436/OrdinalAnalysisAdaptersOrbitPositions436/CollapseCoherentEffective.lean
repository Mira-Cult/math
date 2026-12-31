import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherent
import OrdinalAnalysisAdaptersOrbitPositions436.EffectiveIndex
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

def towerCode (I:Index)(n:Nat):Nat:=Nat.rec 0 (fun _ x=>rawConsCode I.top x 0) n
theorem towerCodeExact (I:Index)(n:Nat):towerCode I n=code (tower I n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change rawConsCode I.top (towerCode I n) 0=rawConsCode I.top (code (tower I n)) 0
    rw [ih]
theorem towerCodeComp (I:Index):Computable (towerCode I):=
  Computable.nat_rec Computable.id (Computable.const 0)
    ((rawConsCodeComp (Computable.const I.top) (Computable.snd.comp Computable.snd)
      (Computable.const 0)).to₂)
theorem topSequenceComp (I:Index):Computable (topSequence I):=
  (succComp.comp (rawConsCodeComp (Computable.const I.bottom) (towerCodeComp I)
    (Computable.const 0))).of_eq
      (fun n=>by rw [towerCodeExact];rfl)

/-- Every returned limit sequence is genuinely computable on the
literal numerical codes. No assumption of a computable global
ordinal-rank function is made. -/
theorem collapseRecursiveChildren {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I)(R:RecursiveIndex I)(rc:RecursiveTagChildren C):
    RecursiveTagChildren (collapseCoherent C e S G) where
  limitComp:=by
    intro n f h
    change collapseKind C e S n=.limit f at h
    cases n with
    | zero=>rw [collapseKindTop] at h;cases h;exact topSequenceComp I
    | succ n=>
      have hn:code (uncode n)+1=n+1:=collapseUncodeCode n
      rw [←hn] at h
      let a:=uncode n
      change collapseKind C e S (code a+1)=.limit f at h
      by_cases ha:rawLegal I a=true
      · cases hd:domain C a with
        | empty=>rw [collapseKindEmpty C e S a ha hd] at h;cases h
        | successor=>rw [collapseKindSucc C e S a ha hd] at h;cases h
        | high μ=>rw [collapseKindHigh C e S a ha hd] at h;cases h
        | numeric=>
          rw [collapseKindNumeric C e S a ha hd] at h
          cases h
          exact succComp.comp (normalizedBranchComp C e S R rc a ha hd)
      · have hzero:collapseKind C e S (code a+1)=.zero:=by
          simp [collapseKind,uncode_code,ha]
        rw [hzero] at h;cases h

/-- Concrete host-level coherent recursive ordinal-index data.
The underlying comparison is actual, and all returned local limit
selectors are proved computable. This is independent of any pure
typed evaluator or ordinary ordinal-value identification. -/
structure CoherentEffectiveIndex where
  effective : EffectiveIndex
  tags : CoherentTags effective.index
  immediate : ImmediateSuccessors tags
  greatest : GreatestTag effective.index
  recursiveChildren : RecursiveTagChildren tags

/-- The actual raw generalized iterative collapse constructor is closed
under repeated application to coherent recursive numerical indices. -/
noncomputable def CoherentEffectiveIndex.collapse (a:CoherentEffectiveIndex):CoherentEffectiveIndex where
  effective:=a.effective.collapse
  tags:=collapseCoherent a.tags a.effective.encoding a.immediate a.greatest
  immediate:=collapseImmediate a.tags a.effective.encoding a.immediate a.greatest
  greatest:=collapseGreatest a.effective.index
  recursiveChildren:=collapseRecursiveChildren a.tags a.effective.encoding a.immediate a.greatest
    a.effective.recursive a.recursiveChildren

noncomputable def CoherentEffectiveIndex.iterate (a:CoherentEffectiveIndex):Nat→CoherentEffectiveIndex
 | 0=>a
 | n+1=>(iterate a n).collapse

theorem CoherentEffectiveIndex.iterateIndex (a:CoherentEffectiveIndex)(n:Nat):
    ((a.iterate (n+1)).effective.index)=collapseIndex ((a.iterate n).effective.index):=rfl

#print axioms CoherentEffectiveIndex.collapse
#print axioms CoherentEffectiveIndex.iterateIndex
end NativeLongAsk.OrderSemantic.OrbitPosition
