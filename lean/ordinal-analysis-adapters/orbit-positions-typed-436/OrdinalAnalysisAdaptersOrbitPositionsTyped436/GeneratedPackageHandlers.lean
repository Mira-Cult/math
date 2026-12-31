import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRawPackages
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (cn)
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def generatedLeafHandler (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy) : Tm g Δ Γ (.arr CN U) := by
  have n := cnGraded g Δ
  have u := UG g Δ
  let z : Tm g Δ Γ (.arr CN U) := Tm.lam n
    (nodePackage (valid.weak CN) (before.weak CN) (Tm.var 0 rfl n)
      (jLeaf (Tm.var 0 rfl n)) (lSucc lZero) dummyChild)
  exact z

def generatedSuccHandler (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy) : Tm g Δ Γ (arrows [CN,U] U) := by
  have n := cnGraded g Δ
  have u := UG g Δ
  let s : Tm g Δ Γ (arrows [CN,U] U) := by
    let C := U::CN::Γ
    let a : Tm g Δ C CN := Tm.var 1 rfl n
    let c : Tm g Δ C U := Tm.var 0 rfl u
    let root := jSucc a (childIndex c (childTag c))
    let child := Tm.lam n (c.weak CN)
    exact Tm.lam n (Tm.lam u (nodePackage (weakenPrefix valid [U,CN]) (weakenPrefix before [U,CN]) a root (childHighIdentity c) child))
  exact s

def generatedLimitHandler (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy) : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN U] U) := by
  have n := cnGraded g Δ
  have u := UG g Δ
  let lim : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN U] U) := by
    let K := Ty.arr CN CN
    let F := Ty.arr CN U
    have hk : Graded g Δ K .star := .arr n n
    have hf : Graded g Δ F .star := .arr n u
    let C := F::K::CN::Γ
    let a : Tm g Δ C CN := Tm.var 2 rfl n
    let k : Tm g Δ C K := Tm.var 1 rfl hk
    let cs : Tm g Δ C F := Tm.var 0 rfl hf
    let i : Tm g Δ (CN::C) CN := Tm.var 0 rfl n
    let ci := (cs.weak CN).app i
    let jChildren := Tm.lam n (childIndex ci (childTag ci))
    let seed := lNum (Tm.lam n (childSeed ci (childTag ci)))
    let child := Tm.lam n ((cs.weak CN).app ((k.weak CN).app i))
    exact Tm.lam n (Tm.lam hk (Tm.lam hf (nodePackage (weakenPrefix valid [F,K,CN])
      (weakenPrefix before [F,K,CN]) a (jLimit a k jChildren) seed child)))
  exact lim

theorem generatedPackageHandlers (tree : Tm g Δ Γ J) (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy) :
    (generatedPackage tree valid before).term = apps (.spec tree.term U)
      [(generatedLeafHandler valid before).term,(generatedSuccHandler valid before).term,(generatedLimitHandler valid before).term] := rfl

#print axioms generatedPackageHandlers
end NativeLongAsk.IterativeCollapseTerms
