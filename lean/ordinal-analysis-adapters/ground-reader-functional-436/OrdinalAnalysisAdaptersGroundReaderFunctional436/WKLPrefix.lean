import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLApproximation
/-! Actual finite branch-prefix reader at caller-supplied depth.
All arithmetic, parent iteration and node lookup are ground recursive. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Aperture.Code
open Ground.Small Ground.Small.Op
open L2Logic.WKL0

def halfStep : PR 2 :=
  ltIf (add (.proj 0) (.proj 0)) (.proj 1) (inc (.proj 0)) (.proj 0)

theorem halfStepExact (a i : Nat) :
    test halfStep a i=if a+a<i then a+1 else a := by
  unfold halfStep test
  rw [runLt,runAdd,runInc]
  rfl

def halfPR : PR 1 := .recN .zero halfStep

theorem halfExact (i : Nat) : unary halfPR i=i/2 := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change test halfStep (unary halfPR i) i=(i+1)/2
    rw [halfStepExact,ih]
    split <;> omega

def ancestor (k : Nat) : Nat→Nat
  | 0=>k
  | n+1=>ancestor k n/2

def parentLoop : Block := .recN (.proj 0) (app (.embed halfPR) (.proj 0))

theorem parentLoopExact (f : Oracle) (n k : Nat) :
    run parentLoop f n k=ancestor k n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (app (.embed halfPR) (.proj 0) : RPR 3).eval f
      (cons (run parentLoop f n k) (cons n (cons k Fin.elim0)))=_
    rw [evApp]
    unfold val
    rw [RPR.embed_eval]
    change unary halfPR (run parentLoop f n k)=_
    rw [halfExact,ih]
    rfl

def prefixRead : Block :=
  app₂ parentLoop (app₂ (.embed minus) (.proj 1) (.proj 0))
    (app finiteNode (.proj 0))

theorem prefixReadExact (f : Oracle) (d m : Nat) :
    run prefixRead f d m=ancestor (val finiteNode f d) (d-m) := by
  unfold prefixRead run
  rw [evApp₂,parentLoopExact,evApp₂,run,RPR.embed_eval,evApp]
  change ancestor (val finiteNode f d) (test minus m d)=_
  rw [runMinus]

theorem ancestorLayer {T : Nat→Prop} (tree : IsTree T)
    (k d : Nat) (h : T k) (layer : InLayer d k) :
    ∀ n≤d, T (ancestor k n) ∧ InLayer (d-n) (ancestor k n) := by
  intro n
  induction n with
  | zero=>intro _; exact ⟨h,by simpa [ancestor] using layer⟩
  | succ n ih=>
    intro hn
    obtain ⟨mem,l⟩:=ih (by omega)
    have dpos : d-n=(d-(n+1))+1 := by omega
    rw [dpos] at l
    have large : 2≤ancestor k n := by
      have x:=l.1
      rw [Nat.pow_succ] at x
      have q : 0<2^(d-(n+1)):=Nat.pow_pos (by decide)
      omega
    exact ⟨parentMem tree large mem,layerParent l⟩

theorem prefixReadLayer (f : Oracle) (d m : Nat) (md : m≤d)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    f (run prefixRead f d m)=0 ∧ InLayer m (run prefixRead f d m) := by
  rw [prefixReadExact]
  obtain ⟨layer,mem,_⟩:=finiteNodeExact f d tree unbounded
  have h:=ancestorLayer tree _ _ mem layer (d-m) (by omega)
  simpa only [show d-(d-m)=m by omega] using h

theorem prefixReadParent (f : Oracle) (d m : Nat) (md : m<d) :
    run prefixRead f d m=run prefixRead f d (m+1)/2 := by
  rw [prefixReadExact,prefixReadExact,show d-m=d-(m+1)+1 by omega]
  rfl

/-- A finite path at depth d, not an infinite branch. -/
theorem prefixReadEdge (f : Oracle) (d m : Nat) (md : m<d) :
    run prefixRead f d (m+1)=2*run prefixRead f d m ∨
    run prefixRead f d (m+1)=2*run prefixRead f d m+1 := by
  have h:=prefixReadParent f d m md
  omega

#print axioms halfExact
#print axioms prefixReadExact
#print axioms prefixReadLayer
#print axioms prefixReadEdge
end Ground.RelativeFrontend
