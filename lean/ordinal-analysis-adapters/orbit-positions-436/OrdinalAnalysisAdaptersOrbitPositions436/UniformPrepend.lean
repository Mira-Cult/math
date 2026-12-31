import OrdinalAnalysisAdaptersOrbitPositions436.UniformCollapse
import OrdinalAnalysisAdaptersOrbitPositions436.CoherentOrbitDemo
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Batch (decoded encoded)

def shiftSeedNum {I:Index}(C:CoherentTags I)(n:Nat):Nat:=
  if (dec n).1=0 then if (dec n).2=0 then 1 else newBottom+3
  else let q:=seedDomain C (dec n).2
       if q=1 then 1 else if q=2 then 2 else shiftTag I (q-3)+3

theorem shiftSeedNumComp {I:Index}(C:CoherentTags I)(U:UniformTags C):Computable (shiftSeedNum C):=by
  have hq:=U.seedComp.comp sndComp
  have htag:Computable (fun n=>shiftTag I (seedDomain C (dec n).2-3)+3):=
    Primrec.nat_add.to_comp.comp ((shiftTagComp I).comp (subComp hq (Computable.const 3))) (Computable.const 3)
  exact (ifComp (boolEqComp fstComp (Computable.const 0))
    (ifComp (boolEqComp sndComp (Computable.const 0)) (Computable.const 1) (Computable.const (newBottom+3)))
    (ifComp (boolEqComp hq (Computable.const 1)) (Computable.const 1)
      (ifComp (boolEqComp hq (Computable.const 2)) (Computable.const 2) htag))).of_eq
    (fun n=>by by_cases h:(dec n).1=0 <;>by_cases h2:(dec n).2=0 <;>
      by_cases h3:seedDomain C (dec n).2=1 <;>by_cases h4:seedDomain C (dec n).2=2 <;>
      simp [shiftSeedNum,h,h2,h3,h4])

theorem shiftSeedExact {I:Index}(C:CoherentTags I)(e:Encoding I)(n:Nat):
    shiftSeedNum C n=seedDomain (prependCoherent C e) n:=by
  change shiftSeedNum C n=(match prependKind C n with | .zero=>1 | .succ μ=>μ+3 | .limit _=>2)
  by_cases h:(dec n).1=0
  · by_cases h2:(dec n).2=0 <;>simp [shiftSeedNum,prependKind,h,h2]
  · cases q:C.kind (dec n).2 with
    | zero=>simp [shiftSeedNum,prependKind,shiftCase,h,seedDomain,q]
    | limit f=>simp [shiftSeedNum,prependKind,shiftCase,h,seedDomain,q]
    | succ μ=>
      have h1:μ+3≠1:=by omega
      have h2:μ+3≠2:=by omega
      simp [shiftSeedNum,prependKind,shiftCase,h,seedDomain,q,h1,h2]

def shiftLimitNum {I:Index}(C:CoherentTags I)(n k:Nat):Nat:=
  if (dec n).1=0 then 0
  else if seedDomain C (dec n).2=2 then shiftTag I (limitValue C (dec n).2 k) else 0

theorem shiftLimitNumComp {I:Index}(C:CoherentTags I)(U:UniformTags C):Computable₂ (shiftLimitNum C):=by
  have ha:=sndComp.comp (Computable.fst : Computable (fun p:Nat×Nat=>p.1))
  have hq:=U.seedComp.comp ha
  exact (ifComp (boolEqComp (fstComp.comp Computable.fst) (Computable.const 0)) (Computable.const 0)
    (ifComp (boolEqComp hq (Computable.const 2))
      ((shiftTagComp I).comp (U.childrenComp.comp ha Computable.snd)) (Computable.const 0))).to₂.of_eq
    (fun p=>by rcases p with ⟨n,k⟩;by_cases h:(dec n).1=0 <;>by_cases q:seedDomain C (dec n).2=2 <;>simp [shiftLimitNum,h,q])

theorem shiftLimitExact {I:Index}(C:CoherentTags I)(e:Encoding I)(n k:Nat):
    shiftLimitNum C n k=limitValue (prependCoherent C e) n k:=by
  change shiftLimitNum C n k=(match prependKind C n with | .limit f=>f k | _=>0)
  by_cases h:(dec n).1=0
  · by_cases h2:(dec n).2=0 <;>simp [shiftLimitNum,prependKind,h,h2]
  · cases q:C.kind (dec n).2 with
    | zero=>simp [shiftLimitNum,prependKind,shiftCase,h,seedDomain,limitValue,q]
    | limit f=>simp [shiftLimitNum,prependKind,shiftCase,h,seedDomain,limitValue,q]
    | succ μ=>
      have h2:μ+3≠2:=by omega
      simp [shiftLimitNum,prependKind,shiftCase,h,seedDomain,q,h2]

theorem prependUniformTags {I:Index}(C:CoherentTags I)(e:Encoding I)(U:UniformTags C):
    UniformTags (prependCoherent C e) where
  seedComp:=(shiftSeedNumComp C U).of_eq (shiftSeedExact C e)
  childrenComp:=(shiftLimitNumComp C U).of_eq (fun p=>shiftLimitExact C e p.1 p.2)

/-- Jointly recursive coherent numerical presentation, closed under the
actual independent generalized iterative collapsing operators. -/
structure UniformCoherentIndex where
  coherent : CoherentEffectiveIndex
  uniform : UniformTags coherent.tags

noncomputable def UniformCoherentIndex.collapse (a:UniformCoherentIndex):UniformCoherentIndex where
  coherent:=a.coherent.collapse
  uniform:=collapseUniformTags a.coherent.tags a.coherent.effective.encoding a.coherent.immediate
    a.coherent.greatest a.uniform a.coherent.effective.recursive

def UniformCoherentIndex.prependOne (a:UniformCoherentIndex):UniformCoherentIndex where
  coherent:=a.coherent.prependOne
  uniform:=prependUniformTags a.coherent.tags a.coherent.effective.encoding a.uniform

noncomputable def UniformCoherentIndex.G (a:UniformCoherentIndex):UniformCoherentIndex:=
  a.prependOne.collapse

theorem zeroUniformTags:UniformTags zeroTags where
  seedComp:=Computable.const 1
  childrenComp:=(Computable.const (α:=Nat×Nat) 0).to₂

def UniformCoherentIndex.zero:UniformCoherentIndex:=⟨CoherentEffectiveIndex.zero,zeroUniformTags⟩
def UniformCoherentIndex.one:UniformCoherentIndex:=UniformCoherentIndex.zero.prependOne

noncomputable def UniformCoherentIndex.GOrbit (a:UniformCoherentIndex):Nat→UniformCoherentIndex
 | 0=>a
 | n+1=>(GOrbit a n).G

#print axioms UniformCoherentIndex.G
#print axioms UniformCoherentIndex.GOrbit
end NativeLongAsk.OrderSemantic.OrbitPosition
