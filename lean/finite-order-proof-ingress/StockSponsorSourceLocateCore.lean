import StockSponsorSourceRoofPR
import SourceProofTransport.Indexed.StockIndexedSourcePRRoute

/-! Numerical source path traversal carries the original ordered Scope
alongside Pf/Ctx. It never recovers a Handle, role, or frame from an
equal printed literal. Successful genuine seeks give the exact address
that the separate original-provider compiler consumes. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceLocate
open Z3Source RichGentzen
open StockTheoryLeafEnvelope (Cursor Root seek move moveWith)
open StockSponsor.Static
open StockSponsorSourceRoofStep (State after)
open StockSponsorSourceRoofPR (afterPR after_exact)
open StockIndexedSourcePRRoute (stateChildPR stateChildExact)
open StockIndexedSourceScopedRoute (scopedChild moveScoped)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open Aperture.Bridge (PR test cons)
open Aperture.Code
open Aperture.Batch (encode decode decoded)
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact)
open StockIndexedUnifiedPRArithmetic (field inspectWord fieldRun inspectVec)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRBounds (packVec)
open StockIndexedUnifiedPRTableAt (three run3 runThree)



def step (z : State) (i : Nat) : Option State :=
  match scopedChild (z.2.1,z.1) i with
  | none => none
  | some (c,p) => some (p,c,after z)

def child : PR 2 :=
  let word := PR.proj 0
  let raw := one pred word
  let p := one first raw
  let c := one first (one second raw)
  let next := two stateChildPR (pair c p) (.proj 1)
  let chosen := one pred next
  chooseZero word .zero (chooseZero next .zero
    (inc (pair (one second chosen) (pair (one first chosen) (one afterPR raw)))))

theorem child_run (w i : Nat) :
    test child w i =
      if w = 0 then 0 else
        let t := decode (w-1)
        let next := test stateChildPR (encode (decode t.2).1 t.1) i
        if next = 0 then 0 else
          let t' := decode (next-1)
          encode t'.2 (encode t'.1 (unary afterPR (w-1)))+1 := by
  unfold test child
  simp only [runChoose,runTwo,runOne,runPred,runPair,runFirst,runSecond,runInc,PR.eval]
  rfl

theorem child_exact (x : State) (i : Nat) :
    test child (code x+1) i = code (step x i) := by
  rcases x with ⟨p,c,L,n⟩
  have top : decode (code (p,c,L,n)) = (code p,code (c,L,n)) := decoded ..
  have inner : decode (code (c,L,n)) = (code c,code (L,n)) := decoded ..
  rw [child_run,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  simp only [top,inner]
  have same : encode (code c) (code p) = StockIndexedSourcePRRoute.scopeWord (c,p) := by rw [ns_eq]; rfl
  rw [same,stateChildExact,after_exact]
  cases h : scopedChild (c,p) i with
  | none => simp only [step,h,StockIndexedSourcePRRoute.stateCode,ite_true] <;> rfl
  | some y =>
    rcases y with ⟨ctx,proof⟩
    simp only [StockIndexedSourcePRRoute.stateCode,step,h,ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel,StockIndexedSourcePRRoute.scopeWord,decoded]
    rw [← ns_eq ctx]
    rfl


def walkStep : PR 3 :=
  let old := PR.proj 0
  let i := PR.proj 1
  let path := PR.proj 2
  two child old (valuePR i path)

def walkLoop : PR 3 := .recN (.proj 0) (three walkStep (.proj 0) (.proj 1) (.proj 3))

theorem walkStepRun (w i : Nat) (path : List Nat) :
    run3 walkStep w i (vec path) = test child w (path[i]?.getD 0) := by
  unfold run3 walkStep
  rw [runTwo,valueExact _ _ _ path rfl]
  rfl

theorem walkLoopRun (n w p : Nat) :
    run3 walkLoop (n+1) w p = run3 walkStep (run3 walkLoop n w p) n p := by
  let old := run3 walkLoop n w p
  change (three walkStep (.proj 0) (.proj 1) (.proj 3)).eval
    (cons old (cons n (cons w (cons p Fin.elim0)))) = _
  rw [runThree]
  rfl

theorem walkPrefix (p : List Nat) (n : Nat) (s : State) (limit : n ≤ p.length) :
    run3 walkLoop n (code s+1) (vec p) = code ((p.take n).foldlM step s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkLoopRun,walkStepRun,ih (by omega)]
    have fits : n < p.length := by omega
    rw [List.getElem?_eq_getElem fits,List.take_succ_eq_append_getElem fits,List.foldlM_append]
    cases chosen : (p.take n).foldlM step s with
    | none => rw [child_run]; rfl
    | some term =>
      rw [show code (some term) = code term+1 from rfl,child_exact]
      simp [List.foldlM]


#print axioms child_exact
#print axioms walkPrefix
end StockSponsorSourceLocate
