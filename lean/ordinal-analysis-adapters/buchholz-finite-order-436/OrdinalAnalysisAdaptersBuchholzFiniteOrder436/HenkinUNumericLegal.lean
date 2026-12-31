import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericScans
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericBefore
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinBoundedPR
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericParameter
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace Literal

open Aperture.Code in
def genCheck (r : PR 3) : PR 4 :=
  let q : PR 4 := .proj 0
  let p : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let a : PR 4 := .proj 3
  let yes := inc (.zero : PR 4)
  eqIf (three generatorPR a i q) yes
    (eqIf (three (ClassicalBuchholz.RelativeNumeric.comparePR r) p q a) yes yes .zero) yes

open Aperture.Code in
def allGenPR (r : PR 3) : PR 3 :=
  four (allBeforePR (genCheck r)) (.proj 2) (.proj 0) (.proj 1) (.proj 2)

open Aperture.Code in
def headPR (r : PR 3) : PR 4 :=
  let p : PR 4 := .proj 0
  let i : PR 4 := .proj 1
  let a : PR 4 := .proj 2
  let t : PR 4 := .proj 3
  let t' := one pred t
  let j := one first t'
  let b := one first (one second t')
  let yes := inc (.zero : PR 4)
  chooseZero t yes (ltIf j i yes
    (eqIf j i
      (eqIf a b yes (chooseZero j
        (three r p b a) (three (ClassicalBuchholz.RelativeNumeric.comparePR r) p b a))) .zero))

open Aperture.Code in
def legalBody (r : PR 3) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  let i := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  chooseZero n yes
    (eqIf (tableLookup n t w) yes
      (eqIf (four (headPR r) p i a t) yes
        (chooseZero i yes
          (eqIf (tableLookup n a w) yes (three (allGenPR r) p i a) .zero)) .zero) .zero)

open Aperture.Code in
def legalPR (r : PR 3) : PR 2 :=
  let p : PR 2 := .proj 0
  let n : PR 2 := .proj 1
  four (legalBody r) n (three (table2PR (legalBody r)) n p .zero) p .zero

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem genCheckEval (r : PR 3) (q p i a : Q B) : at4 (genCheck r) q p i a =
    if at3 generatorPR a i q=O then
      if ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p q a=O then O else Z
    else O := by
  unfold genCheck at4
  simp only [eqIfE',threeE,incE,Equations.zero,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 4)=Fin.succ 0 by rfl,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,
    ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare]
  rfl

theorem allGenExact {H C : Nat} (T : ExposureTables B) (hc : CompareSpec (B:=B) H C) (r : PR 3) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (baseExact : ∀ a b,BaseRel H a b↔Aperture.PRA.at3 r p a b=Aperture.PRA.O) (i a : Q B) :
    Aperture.PRA.at3 (allGenPR r) p i a=Aperture.PRA.O ↔
      ∀ q,T.gen i a q→VGraph B C q a := by
  let args : Fin 3→Q B := Aperture.PRA.push p (Aperture.PRA.push i (Aperture.PRA.push a Fin.elim0))
  have oe : (Aperture.PRA.O : Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  have nz : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by rw [zeroExact,oe];exact (S_ne_zero _).symm
  have allE := (allExact (genCheck r) args a).2
  have av : Aperture.PRA.at3 (allGenPR r) p i a=allValue (genCheck r) a args := by
    unfold Aperture.PRA.at3 allGenPR
    rw [fourE]
    simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
    rfl
  rw [av,oe,allE]
  have localExact (q : Q B) : val (genCheck r) q args=S 0 ↔ (T.gen i a q→VGraph B C q a) := by
    change at4 (genCheck r) q p i a=S 0↔_
    rw [genCheckEval,←oe,←generatorExact T a i q]
    have c: VGraph B C q a↔ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p q a=Aperture.PRA.O :=
      relativePRExact (compareFrom hc) r p baseExact lin.irrefl _ _
    by_cases h:T.gen i a q <;> simp [h,c,nz]
  constructor
  · intro h q hq
    exact (localExact q).mp (h q (genBound T hq)) hq
  · intro h q _
    exact (localExact q).mpr (h q)


open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem headEval (r : PR 3) (p i a t : Q B) :
    at4 (headPR r) p i a t =
      if t=0 then O else if tag t < i then O else if tag t=i then
        if arg t=a then O else if tag t=0 then at3 r p (arg t) a
          else ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p (arg t) a else 0 := by
  unfold headPR at4
  have condEq (x y z : Q B) : Aperture.PRA.cond x y z=if x=0 then y else z := by
    by_cases h:x=0
    · rw [h,ite_eq_left rfl,←zeroExact B,condZ]
    · rw [ite_eq_right h,condNZ (fun e=>h (e.trans (zeroExact B)))]
  simp only [chooseE,ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM,eqIfE',threeE,incE,
    Equations.zero,oneE,fE,gE,predE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,packedLT,condEq,succExact,zeroExact]
  have oe : (O : Q B)=Numerics.S 0 := by unfold O;rw [succExact,zeroExact]
  rw [oe]
  unfold tag arg ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare
  rw [show (a=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.P t))) =
    (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.P t))=a) from propext eq_comm]

theorem headExact {H C : Nat} (hc : CompareSpec (B:=B) H C) (r : PR 3) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (baseExact : ∀ a b,BaseRel H a b↔Aperture.PRA.at3 r p a b=Aperture.PRA.O) (i a t : Q B) :
    rawHead H C i a t↔at4 (headPR r) p i a t=Aperture.PRA.O := by
  rw [headEval]
  unfold rawHead
  have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  have cmp : VGraph B C (arg t) a ↔ ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p (arg t) a=Aperture.PRA.O :=
    relativePRExact (compareFrom hc) r p baseExact lin.irrefl _ _
  by_cases h:t=0
  · simp [h]
  · by_cases lt : tag t < i
    · simp [h,lt]
    · by_cases e:tag t=i
      · subst i
        by_cases q:arg t=a
        · simp [h,lt,q]
        · by_cases z:tag t=0
          · simp [h,q,z,baseExact,Numerics.not_lt (Numerics.le_refl (0:Q B))]
          · simp [h,lt,q,z,cmp]
      · simp [h,lt,e,nz]

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem legalCourse (r : PR 3) (p n : Q B) :
    at2 (legalPR r) p n=course2M (legalBody r) n p Z := by
  unfold at2 legalPR course2M
  rw [fourE,threeE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl,Equations.zero]
  rfl

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem legalBodyEval (r : PR 3) (n row p unused : Q B) :
    at4 (legalBody r) n row p unused=
      if n=0 then O else
      if slot (P n⊖ₚtail n) row=O then
        if at4 (headPR r) p (tag n) (arg n) (tail n)=O then
          if tag n=0 then O else
          if slot (P n⊖ₚarg n) row=O then at3 (allGenPR r) p (tag n) (arg n) else 0
        else 0
      else 0 := by
  unfold at4 legalBody
  have condEq (x y z : Q B) : Aperture.PRA.cond x y z=if x=0 then y else z := by
    by_cases h:x=0
    · rw [h,ite_eq_left rfl,←zeroExact B,condZ]
    · rw [ite_eq_right h,condNZ (fun e=>h (e.trans (zeroExact B)))]
  simp only [chooseE,eqIfE',tableLookupM,fourE,threeE,incE,Equations.zero,oneE,fE,gE,predE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    condEq,succExact,zeroExact]
  have oe : (O : Q B)=Numerics.S 0 := by unfold O;rw [succExact,zeroExact]
  rw [oe]
  rfl

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem legalEval (r : PR 3) (p w : Q B) :
    at2 (legalPR r) p w=if w=0 then O else
      if at2 (legalPR r) p (tail w)=O then
        if at4 (headPR r) p (tag w) (arg w) (tail w)=O then
          if tag w=0 then O else
          if at2 (legalPR r) p (arg w)=O then at3 (allGenPR r) p (tag w) (arg w) else 0
        else 0
      else 0 := by
  rw [legalCourse]
  unfold course2M
  rw [legalBodyEval]
  by_cases h:w=0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    have hT := table2Entry (legalBody r) (tail w) w p Z ((packedLT _ _).mpr (tailLess w h))
    have hA := table2Entry (legalBody r) (arg w) w p Z ((packedLT _ _).mpr (argLess w h))
    rw [←legalCourse] at hT hA
    rw [hT,hA]

theorem legalExact {H C L : Nat} (T : ExposureTables B) (hc : CompareSpec (B:=B) H C)
    (hl : LegalSpec T H C L) (r : PR 3) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (baseExact : ∀ a b,BaseRel H a b↔Aperture.PRA.at3 r p a b=Aperture.PRA.O) :
    ∀ w,VGraph B L w 0↔Aperture.PRA.at2 (legalPR r) p w=Aperture.PRA.O := by
  have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  apply strongInduction (P:=fun w=>VGraph B L w 0↔Aperture.PRA.at2 (legalPR r) p w=Aperture.PRA.O)
  · let h:=root.next .nat
    let w:=Term.here B base
    let v:=graphSeen (h .real L) w (Term.fixed h 0)
    let c:=same (Term.two (legalPR r) (Term.fixed h p) w) (Term.fixed h (Aperture.PRA.O : Q B))
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih
    rw [hl,legalEval]
    unfold rawLegalRule
    by_cases h:w=0
    · simp [h]
    · rw [ite_eq_right h]
      have hT:=ih (tail w) (tailLess w h)
      have hA:=ih (arg w) (argLess w h)
      have head:=headExact hc r p lin baseExact (tag w) (arg w) (tail w)
      have gen:=allGenExact T hc r p lin baseExact (tag w) (arg w)
      rw [hT,hA,head,←gen]
      by_cases t:Aperture.PRA.at2 (legalPR r) p (tail w)=Aperture.PRA.O
      · by_cases hd:at4 (headPR r) p (tag w) (arg w) (tail w)=Aperture.PRA.O
        · by_cases z:tag w=0
          · rw [ite_eq_left t,ite_eq_left hd,ite_eq_left z]
            exact ⟨fun _=>rfl,fun _=>.inr ⟨h,t,hd,.inl z⟩⟩
          · by_cases a:Aperture.PRA.at2 (legalPR r) p (arg w)=Aperture.PRA.O <;> simp [h,t,hd,z,a,nz]
        · simp [h,t,hd,nz]
      · simp [h,t,nz]

#print axioms legalExact
#print axioms allGenExact
end Literal
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

