import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeWordOrder
set_option autoImplicit false

namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (node rawCases nodeNonzero nodeArg nodeTail)
open scoped Classical
noncomputable section
variable {B : Base}
open Aperture.PRA (at3)

theorem termAt3 {Y : Type} {e : Y→Assign.Map} {x y z : Y→Q B} (f : PR 3)
    (xt : Term e x) (yt : Term e y) (zt : Term e z) :
    Term e (fun w=>at3 f (x w) (y w) (z w)) := by
  apply Term.application f
  intro i
  refine Fin.cases xt (fun j=>Fin.cases yt (fun k=>Fin.cases zt (fun l=>Fin.elim0 l) k) j) i

theorem relativePRExact {r : Q B→Q B→Prop} (C : RelativeCompare B r)
    (f : PR 3) (p : Q B) (exactBase : ∀ a b,r a b↔at3 f p a b=Aperture.PRA.O)
    (irrefl : ∀ a,¬r a a) :
    ∀ a b,C.lt a b↔ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare f p a b=Aperture.PRA.O := by
  let cmp := ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare f p
  have nz : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by
    rw [Aperture.PRA.O,succExact,zeroExact]
    exact (S_ne_zero _).symm
  apply strongInduction (P:=fun a=>∀ b,C.lt a b↔cmp a b=Aperture.PRA.O)
  · apply allQ
    let h:=(root.next .nat).next .nat
    let a:=(Term.here B base).old (s:=.nat)
    let b:=Term.here B (ext .nat base)
    let c:=same (termAt3 (ClassicalBuchholz.RelativeNumeric.comparePR f) (Term.fixed h p) a b)
      (Term.fixed h (Aperture.PRA.O : Q B))
    let v:=C.visible h a b
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro a ih b
    rcases rawCases a with ha|⟨i,x,t,ha⟩
    · subst a
      unfold cmp
      rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.compareZeroLeft,zeroExact]
      rw [C.zeroLeft]
      have nz0 : (0 : Q B)≠Aperture.PRA.O := by simpa only [zeroExact] using nz
      by_cases h:b=0 <;> simp [h,nz0]
    · subst a
      rcases rawCases b with hb|⟨j,y,u,hb⟩
      · subst b
        unfold cmp
        rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.compareZeroRight,zeroExact] at *
        have z : (0 : Q B)≠Aperture.PRA.O := by simpa only [zeroExact] using nz
        simp [C.zeroRight,z]
      · subst b
        unfold cmp
        rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.compareNode,packedLT,C.nodeRule]
        have hT:=ih t ((packedLT _ _).mp (nodeTail i x t)) u
        have hA:=ih x ((packedLT _ _).mp (nodeArg i x t)) y
        by_cases lt:i<j
        · simp [lt]
        · by_cases e:i=j
          · subst j
            rw [ite_eq_right lt,ite_eq_left rfl]
            by_cases eq:x=y
            · subst y
              rw [ite_eq_left rfl]
              simp [lt,irrefl,hT,cmp]
            · rw [ite_eq_right eq]
              by_cases z:i=0
              · simp [eq,z,zeroExact,exactBase,Numerics.not_lt (Numerics.le_refl (0 : Q B))]
              · simp [lt,eq,z,zeroExact,hA,cmp]
          · simp [lt,e,nz]
#print axioms relativePRExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

