import StockIndexedSourceNominalPush
import SourceProofTransport.Indexed.StockIndexedSourcePRHeap
import SourceProofTransport.Indexed.StockIndexedSourcePRInferTheory

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourcePRRoofSeed
open Z3Source RichGentzen RichGentzen.Signed
open StockIndexedSourceNominalRoof
open StockIndexedSourceNominalPush
open StockTheoryLeafEnvelope (Root Cursor nominal)
open StockNominalShells (guardsAt)
open Aperture.Code Aperture.Batch Aperture.Bridge
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable (appendPR courseCorrect OnTable priorPR priorEval leEncodeRight)
open StockIndexedSourcePRHeap (root0)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)

def maxDepth : List Nat → Nat
  | [] => 0
  | a::t => max a (maxDepth t)

theorem maxCovers (c : Ctx) (i : Nat) : (c[i]?).getD 0≤maxDepth c := by
  induction c generalizing i with
  | nil => simp [maxDepth]
  | cons a t ih =>
    cases i with
    | zero => simpa [maxDepth] using Nat.le_max_left a (maxDepth t)
    | succ i => exact Nat.le_trans (ih i) (Nat.le_max_right a (maxDepth t))

theorem maxLeast (c : Ctx) (m : Nat) (ok : ∀ i, i<c.length → (c[i]?).getD 0≤m) :
    maxDepth c≤m := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    apply Nat.max_le.mpr
    refine ⟨ok 0 (by simp),ih ?_⟩
    intro i fits
    exact ok (i+1) (by simp; omega)

theorem rootRoof (c : Ctx) :
    bound (guardsAt (nominal []) c)=maxDepth c := by
  apply Nat.le_antisymm
  · apply boundList
    intro a h
    obtain ⟨s,i,allows,small,rfl⟩ := guardShape h
    simp only [signedRoof,roofGuard,nominal,List.foldl_nil,names,E.roof]
    have b := maxCovers c s.level
    change c.depth s≤maxDepth c at b
    omega
  apply maxLeast
  intro i seen
  let s := SortTy.ofLevel i
  have level : s.level=i := SortTy.level_ofLevel i
  have ok : c.allows s=true := by simp [Ctx.allows,level,seen]
  have dep : c.depth s=(c[i]?).getD 0 := by simp [Ctx.depth,List.getD_eq_getElem?_getD,level]
  rw [← dep]
  by_cases empty : c.depth s=0
  · simp [empty]
  have h := fitsOfGuards (nominal []) c s (c.depth s-1) ok (by omega)
  simp [nominal,names,E.roof] at h
  change c.depth s≤bound (guardsAt names c)
  omega

def maxStep : PR 2 :=
  let n := PR.proj 0
  let t := PR.proj 1
  let p := one pred n
  let a := one first p
  let b := priorPR n (one second p) t
  chooseZero n .zero (ltIf a b b a)

def maxDepthPR : PR 1 := appendPR maxStep

theorem maxRun (x table : Nat) :
    test maxStep x table=
      if x=0 then 0 else
        max (decode (x-1)).1 (inspectWord table (x-((decode (x-1)).2+1))) := by
  unfold test maxStep
  simp only [runChoose,runLt,runFirst,runOne,runPred,runSecond,priorEval,PR.eval,
    StockIndexedSourcePRInferTheory.arg2a,StockIndexedSourcePRInferTheory.arg2b]
  split <;> simp [Nat.max_def]
  all_goals split <;> split <;> omega

theorem maxExact (c : Ctx) : Aperture.Code.unary maxDepthPR (vec c)=maxDepth c := by
  unfold maxDepthPR
  apply courseCorrect maxStep (fun n w => ∀ c : Ctx, vec c=n → w=maxDepth c) _ (vec c) c rfl
  intro n t old x e
  rw [maxRun,← e]
  cases x with
  | nil => rfl
  | cons a d =>
    simp only [vec,ite_eq_right (by omega : ¬encode a (vec d)+1=0),Nat.add_sub_cancel,decoded,maxDepth]
    have cell := old (vec d) (by rw [← e]; simp only [vec]; have := leEncodeRight a (vec d); omega) d rfl
    rw [← e] at cell
    simp only [vec] at cell
    rw [cell]

def seedRoofPR : PR 1 := one maxDepthPR (field (.proj 0) 0)

theorem seedRoofExact (R : Root) :
    Aperture.Code.unary seedRoofPR (root R)=
      scopeRoof ⟨R.context,[],[],R.original,[]⟩ := by
  unfold seedRoofPR Aperture.Code.unary
  rw [runOne,fieldRun]
  change Aperture.Code.unary maxDepthPR (inspectWord (root R) 0)=_
  rw [root0,maxExact,scopeRoof,rootRoof]

#print axioms rootRoof
#print axioms seedRoofExact
end StockIndexedSourcePRRoofSeed
