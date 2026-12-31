import NativeQueryComputability.SourceWalkExact
import NativeQueryComputability.SourceComprehensionMachine
set_option linter.unusedSimpArgs false
namespace NativeQuery.SourceWalkExact
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open NativeQuery.SourceLogicalEvents NativeQuery.SourceWalkState
open NativeQuery.SourceWalkFinish NativeQuery.SourceWalkStack
open NativeQuery.ComputableSourceWalk NativeQuery.SourcePortMachine
open NativeQuery.FrameAddressMachine (History Represents)
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceAxiomEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceExchangePlanCode
open Aperture.Graded.PrimitiveDescent.Walk (proof form node term axiomNo)
open Aperture.Batch (decode decoded)
open Aperture.Tier (Ty)
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

theorem WComprehension {c : Ctx} {Δ : Frame c} {h : History} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (hw : (c.allows (.set t) && a.wf (c.push t))=true)
    (l : Ls Δ []) (k : Rs Δ [compFormula t a]) :
    W complexLeaf (envAt h l k) (.comp t a)=emitProof (Comprehension.create c (Exchange.guard c) t a hw) Δ l k := by
  rw [W,walk]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,complexLeaf,
    data,readSortExact,readFmExact,compLeafExact R t a hw l k]
theorem WExt {c : Ctx} {Δ : Frame c} (h : History) (t : SortTy) (ok : c.allows (.set t)=true)
    (l : Ls Δ []) (k : Rs Δ [extFormula t]) :
    W complexLeaf (envAt h l k) (.ext t)=emitProof (ext c t ok) Δ l k := by
  have ht : ty (extFormula t)=allT t.level (allT t.level (fn (eqT t.level 1 0) (eqT t.level 1 0))) := by
    change allT t.level (allT t.level (fn (ty (extBody t)) (ty (equation t 1 0))))=_
    rw [extTy,equationTy]
  rw [W,walk,extExact]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,ht]
theorem WInd {c : Ctx} {Δ : Frame c} (h : History) (a : Fm) (ok : (c.allows .nat && a.wf (c.push .nat))=true)
    (l : Ls Δ []) (k : Rs Δ [indFormula a]) :
    W complexLeaf (envAt h l k) (.ind a)=emitProof (induction c a ok) Δ l k := by
  have ht : ty (indFormula a)=fn (ty a) (fn (fn G (fn (ty a) (ty a))) (fn G (ty a))) := by
    simp [indFormula,ty,Num.tySub,Num.tyNext,universalT]
  rw [W,walk]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,typeFoldExact,induction,offerExact,
    inductionTypedExact,ht]
theorem WEqN {c : Ctx} {Δ : Frame c} (h : History) (t : NumTm)
    (l : Ls Δ []) (k : Rs Δ [.eqN t t]) :
    W complexLeaf (envAt h l k) (.eqRefl .nat (.num t))=emitProof (equalN c t) Δ l k := by
  rw [W,walk,equalNExact]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,term,SortTy.level]
theorem WEqX {c : Ctx} {Δ : Frame c} (h : History) (i : Nat)
    (l : Ls Δ []) (k : Rs Δ [equation .nat i i]) :
    W complexLeaf (envAt h l k) (.eqRefl .real (.setVar .nat i))=emitProof (equalX c i) Δ l k := by
  rw [W,walk,equalXExact]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,term,SortTy.real,SortTy.level]
theorem WEqF {c : Ctx} {Δ : Frame c} (h : History) (t : SortTy) (i : Nat)
    (l : Ls Δ []) (k : Rs Δ [equation (.set t) i i]) :
    W complexLeaf (envAt h l k) (.eqRefl (.set (.set t)) (.setVar (.set t) i))=emitProof (equalF c t i) Δ l k := by
  rw [W,walk,equalFExact]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,term,SortTy.level]
theorem WMoveN {c : Ctx} {Δ : Frame c} (h : History) (a : Fm) (x y : NumTm)
    (l : Ls Δ [.eqN x y,a.subst .nat 0 (.num x)]) (k : Rs Δ [a.subst .nat 0 (.num y)]) :
    W complexLeaf (envAt h l k) (.eqSubst .nat (.num x) (.num y) a)=emitProof (moveN c x y a) Δ l k := by
  rw [W,walk,numericTransportExact]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,term,SortTy.level]
theorem WMoveSet {c : Ctx} {Δ : Frame c} {h : History} (R : Represents h Δ) (t : SortTy) (a : Fm) (i j : Nat)
    (hw : (c.allows (.set t) && (Tm.setVar t i).has c (.set t) && (Tm.setVar t j).has c (.set t) && a.wf (c.push (.set t)))=true)
    (l : Ls Δ [equation t i j,a.subst (.set t) 0 (.setVar t i)]) (k : Rs Δ [a.subst (.set t) 0 (.setVar t j)]) :
    W complexLeaf (envAt h l k) (.eqSubst (.set t) (.setVar t i) (.setVar t j) a)=
      emitProof (Exchange.set c t (.setVar t i) (.setVar t j) a hw) Δ l k := by
  rw [W,walk]
  simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,complexLeaf,
    data,term,SortTy.level,readSortExact,setLeafExact R t a i j hw l k]
theorem WPA {c : Ctx} {Δ : Frame c} (h : History) (ax : PAAxiom) (ok : c.allows .nat=true)
    (l : Ls Δ []) (k : Rs Δ [ax.formula]) :
    W complexLeaf (envAt h l k) (.pa ax)=emitProof (pa c ax ok) Δ l k := by
  rw [W,walk]
  cases ax <;> simp [Aperture.Graded.PrimitiveDescent.Walk.proof,node,NativeQuery.ComputableSourceWalk.hasChild,rule,decoded,kitW,finishState,envAt,top,topExact,data,axiomNo,paIndex,pa,offerExact,axiomTypedExact]
#print axioms WComprehension
#print axioms WMoveSet
#print axioms WPA
end NativeQuery.SourceWalkExact
