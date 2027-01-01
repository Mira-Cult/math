import ArithmeticHenkin.DefinablePrinting
/-! The exact arithmetic induction schema in the named source implies
all definable-predicate induction required for the ACA expansion.
Only two free set names occur in the printed formula. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
universe u
variable {M : Type u} (A : Arithmetic M) (P Q : M→Prop)

theorem Syntax.printSets {n : Nat} (p : Syntax M n) (name : M→Nat) (ρ : Fin n→Nat) :
    ∀ x∈(p.print name ρ).freeSetVars,x=0∨x=1 := by
  induction p with
  | eq | less=>simp [Syntax.print,Form.freeSetVars]
  | left | right=>simp [Syntax.print,Form.freeSetVars]
  | imp p q ih jh=>
    simp only [Syntax.print,Form.freeSetVars,List.mem_append]
    exact fun x h=>h.elim (ih ρ x) (jh ρ x)
  | neg p ih=>exact ih ρ
  | all p ih=>exact ih _

theorem unaryPrint {q : M→Prop} (h : Def A P Q 1 (fun a=>q (a 0))) :
    ∃ p : Form, IsArith p ∧ (∀ X∈p.freeSetVars,X=0∨X=1) ∧
      ∃ a : Nat→M, ∀ v,holds A p (upd a 0 v) (baseSets A P Q)↔q v := by
  classical
  obtain ⟨s,hs⟩:=h.syntax
  let name : M→Nat:=fun c=>2*s.constants.idxOf c+1
  let ρ : Fin 1→Nat:=fun _=>0
  let a : Nat→M:=fun k=>(s.constants[k/2]?).getD A.zero
  let p:=s.print name ρ
  refine ⟨p,s.printArith name ρ,s.printSets name ρ,a,?_⟩
  intro v
  have odd:∀ c∈s.constants,name c%2=1:=by intro c _;unfold name;omega
  have low:∀ i : Fin 1,ρ i<2*1:=by intro i;decide
  have constants:∀ c∈s.constants,upd a 0 v (name c)=c := by
    intro c hc
    have nz:name c≠0:=by unfold name;omega
    have ind:(name c)/2=s.constants.idxOf c:=by unfold name;omega
    simp only [upd,nz,ite_false,a,ind]
    have lt:=List.idxOf_lt_length_iff.mpr hc
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    rfl
  have e:=s.printTruth A P Q name ρ (upd a 0 v) low odd constants
  exact e.trans (by simpa [ρ,upd] using hs (fun i=>upd a 0 v (ρ i)))

/-- PA arithmetic induction over actual source formulas with free
numeric parameters and the two fixed predicate constants. -/
structure PAFormulaModel : Prop where
  succNeZero : ∀ v,A.succ v≠A.zero
  succInject : ∀ {v w},A.succ v=A.succ w→v=w
  addZero : ∀ v,A.add v A.zero=v
  addSucc : ∀ v w,A.add v (A.succ w)=A.succ (A.add v w)
  mulZero : ∀ v,A.mul v A.zero=A.zero
  mulSucc : ∀ v w,A.mul v (A.succ w)=A.add (A.mul v w) v
  lessZero : ∀ v,¬A.less v A.zero
  lessSucc : ∀ v w,A.less v (A.succ w)↔A.less v w∨v=w
  induction : ∀ (p : Form),IsArith p→(∀ i∈p.freeSetVars,i=0∨i=1)→
    ∀ (a : Nat→M) (x : Nat),
      holds A p (upd a x A.zero) (baseSets A P Q)→
      (∀ v,holds A p (upd a x v) (baseSets A P Q)→holds A p (upd a x (A.succ v)) (baseSets A P Q))→
      ∀ v,holds A p (upd a x v) (baseSets A P Q)

theorem PAFormulaModel.expansion (H : PAFormulaModel A P Q) :
    PAWithPredicates A P Q := by
  refine ⟨H.succNeZero,H.succInject,H.addZero,H.addSucc,H.mulZero,H.mulSucc,H.lessZero,H.lessSucc,?_⟩
  intro q h zero step
  obtain ⟨p,hp,hs,a,e⟩:=unaryPrint A P Q h
  have all:=H.induction p hp hs a 0 ((e A.zero).mpr zero)
    (fun v hv=>(e (A.succ v)).mpr (step v ((e v).mp hv)))
  exact fun v=>(e v).mp (all v)

theorem actualPAConservation (H : PAFormulaModel A P Q) {p : Form}
    (d : L2Logic.ACA0.Derives (fun _=>False) p) :
    ∀ a,holds A p a (baseSets A P Q) :=
  fun a=>sourceSound A (H.expansion A P Q) (fun _ h=>False.elim h) d a (baseSets A P Q)

#print axioms unaryPrint
#print axioms PAFormulaModel.expansion
#print axioms actualPAConservation
end L2Logic.ACA0.DefinableSets
