import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeWordOrder
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
variable {r : Q B→Q B→Prop} (C : RelativeCompare B r) (rv : BinaryVisible B r)
variable (gen : (generatorSpec B).Scan)
def headGuard (i a t : Q B) := t=0 ∨ C.headLess (tag t) (arg t) i a ∨ (tag t=i∧arg t=a)

include rv in
theorem headSeen {Y : Type} {e : Y→Assign.Map} {i a t : Y→Q B}
    (hr : Rich e) (it : Term e i) (aat : Term e a) (tt : Term e t) :
    Form B.table e (fun y=>headGuard C (i y) (a y) (t y)) := by
  let z:=Term.fixed hr (0 : Q B)
  let j:=tagVisible hr tt
  let b:=argVisible hr tt
  exact Form.disj (same tt z) (Form.disj
    (Form.disj (seenLt j it) (Form.conj (same j it) (Form.disj
      (Form.conj (same j z) (rv hr b aat))
      (Form.conj (same j z).neg (Form.conj (same b aat).neg (C.visible hr b aat))))))
    (Form.conj (same j it) (same b aat)))

def legalRule (G : Nat) (w _ : Q B) :=
  w=0 ∨ (w≠0∧VGraph B G (tail w) 0∧headGuard C (tag w) (arg w) (tail w)∧
    (tag w=0 ∨ (tag w≠0∧VGraph B G (arg w) 0∧
       ∀ q,gen.contains (tag w) (arg w) q→C.lt q (arg w))))

include rv in
theorem legalRuleVis : RowVisible B (legalRule C gen) := by
  intro Y e G w key hr g wt _
  let z:=Term.fixed hr (0 : Q B)
  let it:=tagVisible hr wt
  let aat:=argVisible hr wt
  let tt:=tailVisible hr wt
  apply Form.disj (same wt z)
  apply Form.conj (same wt z).neg
  apply Form.conj (graphSeen g tt z)
  apply Form.conj (headSeen C rv hr it aat tt)
  apply Form.disj (same it z)
  apply Form.conj (same it z).neg
  apply Form.conj (graphSeen g aat z)
  apply allQ
  let q:=Term.here B e
  let hr' := hr.next .nat
  exact Form.arr (gen.visible hr' it.old aat.old q) (C.visible hr' q aat.old)

theorem legalRuleLocal : Local B (legalRule C gen) := by
  intro G H w h key
  by_cases wz:w=0
  · simp [legalRule,wz]
  · unfold legalRule
    rw [h (tail w) (tailLess w wz) 0,h (arg w) (argLess w wz) 0]

structure LegalTable where
  G : Nat
  spec : ∀ w key,VGraph B G w key↔legalRule C gen G w key

include rv in
theorem existsLegal : Nonempty (LegalTable C gen) := by
  obtain ⟨G,h⟩:=setRecursion (legalRuleVis C rv gen) (legalRuleLocal C gen)
  exact ⟨⟨G,h⟩⟩

namespace LegalTable
variable {C gen} (L : LegalTable C gen)
def legal (w : Q B) := VGraph B L.G w 0
theorem visible : UnaryVisible B L.legal := fun h t=>graphSeen (h .real L.G) t (Term.fixed h 0)
theorem zero : L.legal 0 := by rw [legal,L.spec];exact .inl rfl
theorem nodeIff (j a t : Q B) : L.legal (node j a t) ↔
    L.legal t ∧ headGuard C j a t ∧ (j=0 ∨ (j≠0∧L.legal a∧∀ q,gen.contains j a q→C.lt q a)) := by
  rw [legal,L.spec]
  simp [legalRule,RelativeCompare.nodeNZ,legal]

def PLegal (p : Q B) := left p≠0 ∧ L.legal (right p) ∧
    ∀ q,gen.contains (left p) (right p) q→C.lt q (right p)
theorem pVisible : UnaryVisible B L.PLegal := by
  intro Y e p hr pt
  let i := leftVisible hr pt
  let a := rightVisible hr pt
  apply Form.conj (same i (Term.fixed hr 0)).neg
  apply Form.conj (L.visible hr a)
  apply allQ
  let q:=Term.here B e
  let hr' := hr.next .nat
  exact Form.arr (gen.visible hr' i.old a.old q) (C.visible hr' q a.old)

theorem positiveNode {j a t : Q B} (h : L.legal (node j a t)) (hj : j≠0) :
    L.PLegal (join j a) := by
  obtain ⟨_,_,e⟩ := (L.nodeIff _ _ _).mp h
  rcases e with e|⟨_,ha,hg⟩
  · exact (hj e).elim
  · simp only [PLegal,leftJoin,rightJoin]
    exact ⟨hj,ha,hg⟩

#print axioms existsLegal
#print axioms nodeIff
end LegalTable
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

