import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostSourceNumerals
import FiniteOrderAnalysis.HenkinDecoratedTrie
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericSupport
import FiniteOrderCollapsing.PRA.LazyPRAModelFollow
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinWordOrder FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinReachability FiniteOrderAnalysis.HenkinRootAccessibility
open FiniteTrace.LazyNumeric
open ClassicalBuchholz.FullObject.Compare
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem followSeen {Y : Type} {a : Y→Assign.Map} {c p : Y→Q B}
    (tc : Term a c) (tp : Term a p) : Term a (fun y=>followM (c y) (p y)) := by
  exact Term.two followPR tc tp

theorem succSeen {Y : Type} {a : Y→Assign.Map} {c : Y→Q B} (tc : Term a c) :
    Term a (fun y=>Aperture.PRA.S (c y)) := Term.one PR.succ tc

theorem followZeroSource : ∀ p : Q B,followM Z p=Z := by
  apply strongInduction
  · apply unaryPredicate
    intro Y a p hr tp
    exact same (followSeen (Term.fixed hr Z) tp) (Term.fixed hr Z)
  · intro p ih
    rcases word p with hp|⟨a,t,rfl⟩
    · subst p
      rw [←zeroExact B,followNilM]
    · rw [←ClassicalBuchholz.FullObject.Words.packedPush,followConsM,followItemE,ite_eq_left rfl]
      exact ih t (tail_lt _ _)

theorem followReachSource : ∀ p c d : Q B,followM (Aperture.PRA.S c) p=Aperture.PRA.S d→Reach B Child c d := by
  apply strongInduction
  · apply unaryPredicate
    intro Y a p hr tp
    apply allQ
    let c:=Term.here B a
    apply allQ
    let d:=Term.here B (ext .nat a)
    let hh := (hr.next .nat).next .nat
    apply Form.arr
    · exact same (followSeen (succSeen c.old) tp.old.old) (succSeen d)
    · exact reachSeen childVisible hh c.old d
  · intro p ih c d hp
    rcases word p with he|⟨a,t,rfl⟩
    · rw [he,←zeroExact B,followNilM] at hp
      exact (Aperture.PRA.Equations.inj _ _ hp) ▸ refl c
    · rw [←ClassicalBuchholz.FullObject.Words.packedPush,followConsM,followItemE,ite_eq_right (Aperture.PRA.Equations.nz _),Aperture.PRA.predS] at hp
      let q:=nextM c (fieldM 1 a) (fieldM 2 a)
      have hn : q≠Z := by
        intro h
        change followM q t=Aperture.PRA.S d at hp
        rw [h,followZeroSource] at hp
        exact Aperture.PRA.Equations.nz _ hp.symm
      have e : q=Aperture.PRA.S (Aperture.PRA.P q):=(Aperture.PRA.pos hn).symm
      change followM q t=Aperture.PRA.S d at hp
      rw [e] at hp
      exact HenkinReachability.trans (edge ⟨_,_,e⟩) (ih t (tail_lt _ _) _ _ hp)

#print axioms followZeroSource
#print axioms followReachSource
end
end FiniteOrderAnalysis.HenkinCostAccessibility
