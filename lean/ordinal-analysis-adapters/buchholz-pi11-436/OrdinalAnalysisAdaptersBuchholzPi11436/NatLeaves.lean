import OrdinalAnalysisAdaptersBuchholzPi11436.TaggedLeaves
import ParameterFreeReadersCoding.NativeCodeInduction

/-! The actual natural-order arithmetic leaves of the finite-cut
trace, proved in the original object PA/ACA Hilbert calculus. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open LogicCommon.Hilbert
open Aperture.Bridge

private theorem ltTransport {T : F→Prop} {Γ : List F} {t u v : NTerm}
    (h : D T Γ (.eq u v)) (l : D T Γ (.lt t u)) : D T Γ (.lt t v) := by
  let z := PALogic.PAControls.freshVar t.vars
  have hz : z∉t.vars := PALogic.PAControls.freshVar_not_mem _
  let p : F := .lt t (.var z)
  have hSub := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z u v p trivial trivial))
  have he : D T Γ (.imp (.eq u v) (.imp (.lt t u) (.lt t v))) := by
    simpa [p,Form.subst0,PALogic.Spec.PA.Term.subst,
      PALogic.PAControls.term_subst_of_not_mem t z u hz,
      PALogic.PAControls.term_subst_of_not_mem t z v hz] using hSub
  exact mp (mp he h) l

theorem natZeroLeaf (other : PR 2) (T : F→Prop) {e R}
    (h : Tr (buchholzAtoms other) e natZeroStatement R) :
    L2Logic.ACA0.Derives T R := by
  cases h with
  | all he hf h =>
    cases h with
    | imp hA hB =>
      cases hA
      cases hB
      rename_i x
      let t : NTerm := .var x
      let Γ : List F := [atomFormula other 0 [.num 13,t,.zero]]
      have a : D T Γ (.lt t .zero) := mp (natTagForward other t .zero) (hyp (by simp [Γ]))
      have b : D T Γ (.neg (.lt t .zero)) := lift (.ax (.ltZero t))
      have c : D T Γ (.neg (.eq .zero .zero)) := mp (mp ((under T Γ).ex_falso _ _) b) a
      exact .gen0 _ (introImp (Γ:=[]) c)

theorem natSuccSplitBase (other : PR 2) (T : F→Prop) {e R}
    (h : Tr (buchholzAtoms other) e natSuccSplitBody R) :
    L2Logic.ACA0.Derives T R := by
  cases h with
  | imp hS h =>
    cases h with
    | imp hLT h =>
      cases h with
      | imp hNot hEq =>
        cases hS
        cases hLT
        cases hNot with
        | imp hN hB =>
          cases hN
          cases hB
          cases hEq
          let t := atArg (.var 0) e
          let s := atArg (.var 1) e
          let n := atArg (.var 2) e
          let A := Form.eq (.succ n) s
          let L := atomFormula other 0 [.num 13,t,s]
          let N := Form.imp (atomFormula other 0 [.num 13,t,n]) (.neg (.eq .zero .zero))
          let Γ := [A,L,N]
          have hs : D T Γ A := hyp (by simp [Γ])
          have hl : D T Γ (.lt t s) := mp (natTagForward other t s) (hyp (by simp [Γ,L]))
          have lt : D T Γ (.lt t (.succ n)) := ltTransport (eqSymm hs) hl
          have split : D T Γ (.or (.lt t n) (.eq t n)) :=
            mp ((under T Γ).iff_mp (lift (.ax (.ltSucc t n)))) lt
          have bad : D T Γ (.imp (.lt t n) (.eq t n)) := by
            let Δ := Γ++[Form.lt t n]
            have l : D T Δ (.lt t n) := hyp (by simp [Δ])
            have hAt : D T Δ (atomFormula other 0 [.num 13,t,n]) := mp (natTagBack other t n) l
            have hn : D T Δ N := hyp (by simp [Δ,Γ])
            have b : D T Δ (.neg (.eq .zero .zero)) := mp hn hAt
            have q : D T Δ (.eq t n) := mp (mp ((under T Δ).ex_falso _ _) b) (eqRefl _)
            exact introImp q
          have eq : D T Γ (.eq t n) := mp ((under T Γ).or_elim bad ((under T Γ).imp_id _)) split
          have result : D T Γ (atomFormula other 0 [.zero,t,n]) := mp (eqTagBack other t n) eq
          exact introImp (Γ:=[]) (introImp (Γ:=[A]) (introImp (Γ:=[A,L]) result))

theorem natSuccSplitLeaf (other : PR 2) (T : F→Prop) {e R}
    (ge : good e) (h : Tr (buchholzAtoms other) e natSuccSplitStatement R) :
    L2Logic.ACA0.Derives T R :=
  allCloseDerives T 3 _ (fun _ _ _ h=>natSuccSplitBase other T h) ge h

#print axioms natZeroLeaf
#print axioms natSuccSplitLeaf
end ParameterFreeReaders.ObjectID.Named
