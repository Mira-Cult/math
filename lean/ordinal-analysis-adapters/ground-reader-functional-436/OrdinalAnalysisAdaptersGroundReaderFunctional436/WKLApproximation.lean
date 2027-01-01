import OrdinalAnalysisAdaptersGroundReaderFunctional436.DeltaApproximation
import L2Logic.WeakKonigPaths
/-! Primitive-recursive finite-level choice for the *actual* positive heap
tree of the WKL source axiom. The term chooses a node only at a supplied
finite level. It is not a computable infinite branch selector. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Aperture.Code
open Ground.Small Ground.Small.Op
open L2Logic.WKL0

def plusR {n : Nat} (a b : RPR n) : RPR n :=
  app₂ (.embed plus) a b

theorem plusREval {n : Nat} (a b : RPR n) (f : Oracle) (xs : Fin n→Nat) :
    (plusR a b).eval f xs=a.eval f xs+b.eval f xs := by
  rw [plusR,evApp₂,run,RPR.embed_eval]
  exact (runPlus _ _).trans (Nat.add_comm _ _)

def layerSize : RTerm := .recN one (plusR (.proj 0) (.proj 0))

theorem layerSizeExact (f : Oracle) (d : Nat) : val layerSize f d=2^d := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    change (plusR (.proj 0) (.proj 0)).eval f
      (cons (val layerSize f d) (cons d Fin.elim0))=_
    rw [plusREval,Nat.pow_succ]
    change val layerSize f d + val layerSize f d = 2^d*2
    omega

def candidateNode : RPR 3 := plusR (.proj 1) (.proj 2)

def layerStep : RPR 3 :=
  pick (.proj 0)
    (pick (app .ask candidateNode) candidateNode .zero)
    (.proj 0)

def scanLayer : Block := .recN .zero layerStep

theorem layerStepExact (f : Oracle) (a i base : Nat) :
    layerStep.eval f (cons a (cons i (cons base Fin.elim0)))=
      if a=0 then (if f (i+base)=0 then i+base else 0) else a := by
  unfold layerStep
  rw [evPick,evPick,evApp,candidateNode,plusREval]
  rfl

theorem scanLayerExact (f : Oracle) (N base : Nat) (pos : 0<base) :
    let a := run scanLayer f N base
    (a=0 ↔ ∀ j<N,f (j+base)≠0) ∧
      (a≠0 → base≤a ∧ a<base+N ∧ f a=0 ∧ ∀ j<a,j≥base→f j≠0) := by
  induction N with
  | zero=>
    change (0=0 ↔ ∀ j<0,f (j+base)≠0) ∧
      (0≠0 → base≤0 ∧ 0<base+0 ∧ f 0=0 ∧ ∀ j<0,j≥base→f j≠0)
    simp
  | succ N ih=>
    obtain ⟨zero,good⟩ := ih
    change let a := layerStep.eval f (cons (run scanLayer f N base)
      (cons N (cons base Fin.elim0)))
      (a=0 ↔ ∀ j<N+1,f (j+base)≠0) ∧
      (a≠0 → base≤a ∧ a<base+(N+1) ∧ f a=0 ∧ ∀ j<a,j≥base→f j≠0)
    rw [layerStepExact]
    by_cases h : run scanLayer f N base=0
    · simp only [h,ite_true]
      by_cases seen : f (N+base)=0
      · simp only [seen,ite_true]
        constructor
        · constructor
          · omega
          · intro all
            exact False.elim (all N (by omega) seen)
        · intro _
          refine ⟨by omega,by omega,trivial,fun j hj ge=>?_⟩
          have q := zero.mp h (j-base) (by omega)
          rwa [show j-base+base=j by omega] at q
      · simp only [seen,ite_false]
        constructor
        · refine ⟨fun _ j hj=>?_,fun _=>trivial⟩
          by_cases e : j=N
          · subst j; exact seen
          · exact zero.mp h j (by omega)
        · intro impossible
          exact False.elim (impossible rfl)
    · simp only [h,ite_false]
      obtain ⟨lo,hi,yes,least⟩:=good h
      constructor
      · constructor
        · intro bad; exact False.elim bad
        · intro all
          exact False.elim (all (run scanLayer f N base-base) (by omega)
            (by rwa [show run scanLayer f N base-base+base=run scanLayer f N base by omega]))
      · intro _
        exact ⟨lo,by omega,yes,least⟩

def finiteNode : RTerm := app₂ scanLayer layerSize layerSize

theorem finiteNodeExact (f : Oracle) (d : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    InLayer d (val finiteNode f d) ∧ f (val finiteNode f d)=0 ∧
      ∀ k,InLayer d k→f k=0→val finiteNode f d≤k := by
  have eq : val finiteNode f d=run scanLayer f (2^d) (2^d) := by
    unfold finiteNode val
    rw [evApp₂]
    change run scanLayer f (val layerSize f d) (val layerSize f d)=_
    rw [layerSizeExact]
  rw [eq]
  have pos : 0<2^d := Nat.pow_pos (by decide)
  obtain ⟨zero,good⟩:=scanLayerExact f (2^d) (2^d) pos
  obtain ⟨k,hk,lh⟩:=layerExists tree unbounded d
  have ne : run scanLayer f (2^d) (2^d)≠0 := by
    intro h
    have upper := lh.2
    rw [Nat.pow_succ] at upper
    have bad:=zero.mp h (k-2^d) (by have := lh.1; omega)
    rw [show k-2^d+2^d=k by have := lh.1; omega] at bad
    exact bad hk
  obtain ⟨lo,hi,yes,least⟩:=good ne
  refine ⟨⟨lo,by rw [Nat.pow_succ]; omega⟩,yes,fun j lj hj=>?_⟩
  apply Nat.le_of_not_gt
  intro no
  exact least j no lj.1 hj

#print axioms finiteNodeExact
end Ground.RelativeFrontend
