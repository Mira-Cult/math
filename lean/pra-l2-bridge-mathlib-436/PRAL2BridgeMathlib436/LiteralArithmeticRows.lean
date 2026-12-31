import PRAL2BridgeMathlib436.ArithmeticAxiomSchemas

/-! The arithmetic row instances of the actual source axiom checker.
The row code is checked by definitional equality; truth is transferred
from universally quantified PRA-model arithmetic identities. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def termHeightArg (i : Nat) : PR 1:=one termHeightLiteral (rowArg i)
def termHeightRoster (m : Nat) : List (PR 1) := List.ofFn (fun i:Fin m=>termHeightArg i.val)
def rowArgs (m : Nat) : Fin m→PR 1 := fun i=>rowArg i.val
def liftedRowArgs (m : Nat) : Fin m→PR 4 := fun i=>lift2 (axArg i.val)

theorem axTermValidLift (i : Nat) (e n a b : Term)
    (d : D T Γ (graph (axInputGuard (termHeightArg i)) (args2 e n) (.num 1))) :
    D T Γ ((termValid (lift2 (axArg i))).compile (terms4 e n a b)) := by
  let p:=lift2 (axInputGuard (termHeightArg i))
  let q:=ltIf .zero (one termHeightLiteral (lift2 (axArg i))) (constant 1) .zero
  have h : D T Γ (graph p (terms4 e n a b) (.num 1)):=(lift2Value _ e n a b _).mpr d
  apply graphFromModelPredicateImp p q ?_ (terms4 e n a b) h
  intro M _ _ xs ha
  have hValue : eval p xs=if eval (one termHeightLiteral (lift2 (axArg i))) xs=Z then Z else O := by
    change eval (lift2 (axInputGuard (termHeightArg i))) xs=_
    rw [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,termHeightArg,rowArg,at1,oneE,oneE,listArgM,Equations.proj]
    rw [lift2M,at2,axArg,listArgM]
    rfl
  rw [hValue] at ha
  have nz : eval (one termHeightLiteral (lift2 (axArg i))) xs≠Z := by
    intro he
    rw [he] at ha
    simp only [ite_true] at ha
    exact Equations.nz Z ha.symm
  have lt : eval (.zero : PR 4) xs<ₚeval (one termHeightLiteral (lift2 (axArg i))) xs:=by
    rw [Equations.zero,←pos nz]
    exact leSucc (leZ _)
  change eval (ltIf .zero (one termHeightLiteral (lift2 (axArg i))) (constant 1) .zero) xs=O
  rw [ltIfYes _ _ _ _ _ lt,constE];rfl

theorem liftedRowModel {m : Nat} {M : Type} [Ops M] [Model M] (f : ArithTemplate m) (xs : Fin 4→M) :
    eval (lift2 (one (f.compile (rowArgs m)).code axInput)) xs=eval (f.compile (liftedRowArgs m)).code xs := by
  rw [lift2M,at2,oneE,at1,ArithTemplate.codeModel,ArithTemplate.codeModel]
  congr 1
  funext i
  simp only [rowArgs,Equations.proj,rowArg,listArgM,liftedRowArgs,lift2M,at2,axArg]
  rfl

theorem arithmeticRowTruth {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S) (i : Fin literalRows.length)
    (f : ArithTemplate m)
    (row : literalRows[i]=rowPR m (termHeightRoster m) (constant 1) (f.compile (rowArgs m)).code)
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,f.meaning xs)
    (e n a b c : Term) (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag : D T Γ (graph (axTag i.val) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  let res:=(f.compile (rowArgs m)).code
  have facts:=axRowFacts i m (termHeightRoster m) (constant 1) res row (args2 e n) ok tag
  have vv : ∀ j,D T Γ ((termValid (liftedRowArgs m j)).compile (terms4 e n a b)) := by
    intro j
    apply axTermValidLift j.val e n a b
    exact facts.heights _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have d:=ArithTemplate.truthFromModels f (liftedRowArgs m) (.proj 2) (.proj 3) (terms4 e n a b) h vv law
  have g:=schemaCodeReadback res _ e n a b c (fun _ _ _ xs=>liftedRowModel f xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

-- The literal arithmetic row schema formulas; no duplicated inference code.
def arith9 : ArithTemplate 1 := .eq (.arg 0) (.arg 0)
def arith11 : ArithTemplate 1 := .neg (.eq (.succ (.arg 0)) .zero)
def arith12 : ArithTemplate 2 := .imp (.eq (.succ (.arg 0)) (.succ (.arg 1))) (.eq (.arg 0) (.arg 1))
def arith13 : ArithTemplate 1 := .eq (.add (.arg 0) .zero) (.arg 0)
def arith14 : ArithTemplate 2 := .eq (.add (.arg 0) (.succ (.arg 1))) (.succ (.add (.arg 0) (.arg 1)))
def arith15 : ArithTemplate 1 := .eq (.mul (.arg 0) .zero) .zero
def arith16 : ArithTemplate 2 := .eq (.mul (.arg 0) (.succ (.arg 1))) (.add (.mul (.arg 0) (.arg 1)) (.arg 0))
def arith17 : ArithTemplate 1 := .neg (.lt (.arg 0) .zero)
def arith18 : ArithTemplate 2 := ArithTemplate.iffCode (.lt (.arg 0) (.succ (.arg 1)))
  (ArithTemplate.or (.lt (.arg 0) (.arg 1)) (.eq (.arg 0) (.arg 1)))

namespace ArithLaws
variable {M : Type} [Ops M] [Model M]
def timesM (x y : M) := at2 timesPR x y

theorem timesMZero (y : M) : timesM Z y=Z := by
  unfold timesM at2 timesPR
  rw [Equations.recZ,Equations.zero]

theorem timesMSucc (x y : M) : timesM (S x) y=timesM x y⊕ₚ y := by
  unfold timesM at2 timesPR
  rw [Equations.recS,addE,Equations.proj,Equations.proj];rfl

theorem timesMZeroRight (x : M) : timesM x Z=Z := by
  refine Model.induction (fun i=>timesM i Z=Z) (by unfold timesM;pra_matrix) (timesMZero _) ?_ x
  intro i ih
  rw [timesMSucc,ih,addZ]

theorem timesMSuccRight (x y : M) : timesM x (S y)=timesM x y⊕ₚx := by
  refine Model.induction (fun i=>timesM i (S y)=timesM i y⊕ₚ i) (by unfold timesM;pra_matrix) ?_ ?_ x
  · rw [timesMZero,timesMZero,addZ]
  · intro i ih
    rw [timesMSucc,ih,timesMSucc,addS,addS,Aperture.PRA.addAssoc,Aperture.PRA.addAssoc,Aperture.PRA.addComm i y]

theorem law9 (xs : Fin 1→M) : arith9.meaning xs := rfl
theorem law11 (xs : Fin 1→M) : arith11.meaning xs := Equations.nz _
theorem law12 (xs : Fin 2→M) : arith12.meaning xs := by
  intro h
  change S (xs 0)=S (xs 1) at h
  change xs 0=xs 1
  simpa only [predS] using congrArg P h
theorem law13 (xs : Fin 1→M) : arith13.meaning xs := addZ _
theorem law14 (xs : Fin 2→M) : arith14.meaning xs := addS _ _
theorem law15 (xs : Fin 1→M) : arith15.meaning xs := timesMZeroRight _
theorem law16 (xs : Fin 2→M) : arith16.meaning xs := timesMSuccRight _ _
theorem law17 (xs : Fin 1→M) : arith17.meaning xs := noSuccZ _
theorem law18 (xs : Fin 2→M) : arith18.meaning xs := by
  let x:=xs 0;let y:=xs 1
  have eq : x<ₚS y ↔ x≤ₚy := by unfold LTh LEq;rw [subSS]
  change ¬((x<ₚS y→(¬x<ₚy→x=y))→¬((¬x<ₚy→x=y)→x<ₚS y))
  intro h
  apply h
  · intro a b
    exact (ltOrEq (eq.mp a)).resolve_left b
  · intro a
    apply eq.mpr
    rcases leOrLt x y with l|g
    · exact l
    · have ne : ¬x<ₚy:=fun q=>notLT _ (leTrans q (leTrans (leStep _) g))
      exact (a ne) ▸ leR _
end ArithLaws

theorem row9Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 9) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨9,by decide⟩ arith9 rfl (fun _ _ _ xs=>ArithLaws.law9 xs) e n a b c ok tag dc

theorem row11Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 11) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨11,by decide⟩ arith11 rfl (fun _ _ _ xs=>ArithLaws.law11 xs) e n a b c ok tag dc

theorem row12Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 12) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨12,by decide⟩ arith12 rfl (fun _ _ _ xs=>ArithLaws.law12 xs) e n a b c ok tag dc

theorem row13Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 13) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨13,by decide⟩ arith13 rfl (fun _ _ _ xs=>ArithLaws.law13 xs) e n a b c ok tag dc

theorem row14Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 14) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨14,by decide⟩ arith14 rfl (fun _ _ _ xs=>ArithLaws.law14 xs) e n a b c ok tag dc

theorem row15Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 15) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨15,by decide⟩ arith15 rfl (fun _ _ _ xs=>ArithLaws.law15 xs) e n a b c ok tag dc

theorem row16Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 16) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨16,by decide⟩ arith16 rfl (fun _ _ _ xs=>ArithLaws.law16 xs) e n a b c ok tag dc

theorem row17Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 17) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨17,by decide⟩ arith17 rfl (fun _ _ _ xs=>ArithLaws.law17 xs) e n a b c ok tag dc

theorem row18Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 18) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  arithmeticRowTruth h ⟨18,by decide⟩ arith18 rfl (fun _ _ _ xs=>ArithLaws.law18 xs) e n a b c ok tag dc

#print axioms row9Truth
#print axioms row18Truth
end L2Logic.CodedOmega.Literal.L2Transfer
