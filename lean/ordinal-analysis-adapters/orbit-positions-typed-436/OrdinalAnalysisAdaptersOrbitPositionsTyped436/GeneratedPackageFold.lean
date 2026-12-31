import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageHelpers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Exported fold at arbitrary answer R; each high argument is
localized through its designated child package, not a global cast. -/
def nodeFold (child : Tm g Δ Γ (.arr CN U)) : Tm g Δ Γ (foldType PL L) := by
  let R := Ty.var 0
  let S := Ty.arr R R
  let N := Ty.arr (.arr CN R) R
  let H := arrows [CN,.arr PL R] R
  let F := Ty.arr W R
  let D := Kind.star::Δ
  let C := L::H::N::S::R::Γ.map (fun a => a.ren (·+1))
  have hr : Graded g D R .star := varZeroG _ _
  have hs : Graded g D S .star := .arr hr hr
  have hn : Graded g D N .star := .arr (.arr (cnGraded _ _) hr) hr
  have hh : Graded g D H .star := .arr (cnGraded _ _) (.arr (.arr (PLG _ _) hr) hr)
  have hf : Graded g D F .star := .arr (WG _ _) hr
  let z : Tm g D C R := Tm.var 4 rfl hr
  let s : Tm g D C S := Tm.var 3 rfl hs
  let n : Tm g D C N := Tm.var 2 rfl hn
  let h : Tm g D C H := Tm.var 1 rfl hh
  let x : Tm g D C L := Tm.var 0 rfl (LG _ _)
  let low : Tm g D C (.arr CN U) := weakenPrefix (child.weakType .star) [L,H,N,S,R]
  let high : Tm g D C (arrows [CN,F] R) := by
    let b : Tm g D (F::CN::C) CN := Tm.var 1 rfl (cnGraded _ _)
    let f : Tm g D (F::CN::C) F := Tm.var 0 rfl hf
    let u := (weakenPrefix low [F,CN]).app b
    exact Tm.lam (cnGraded _ _) (Tm.lam hf ((((weakenPrefix h [F,CN]).app b).app (localizeHigh u b f hr))))
  exact Tm.gen (Tm.lam hr (Tm.lam hs (Tm.lam hn (Tm.lam hh (Tm.lam (LG _ _)
    (lFold x hr (.cons z (.cons s (.cons n (.cons high .nil))))))))))

#print axioms nodeFold
end NativeLongAsk.IterativeCollapseTerms
