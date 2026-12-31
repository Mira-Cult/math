import PRAL2BridgeMathlib436.LiteralAxiomBranches
import PRAL2BridgeMathlib436.ModelComputedInference

/-! Literal truth of all three propositional axiom schemas at arbitrary
accepted numerical formula codes in the original verifier. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def heightArg (i : Nat) : PR 1 := one formHeightLiteral (listArgPR i (.proj 0))
def pr4Inputs : Fin 2→PR 4 := Fin.cases (.proj 0) (Fin.cases (.proj 1) Fin.elim0)
def lift2 (p : PR 2) : PR 4 := .comp p pr4Inputs
def k1Code {m : Nat} (p q : PR m) := code2 3 p (code2 3 q p)
def k2Code {m : Nat} (p q r : PR m) := code2 3 (code2 3 p (code2 3 q r)) (code2 3 (code2 3 p q) (code2 3 p r))
def k3Code {m : Nat} (p q : PR m) := code2 3 (code2 3 (code1 4 q) (code1 4 p)) (code2 3 p q)
def rowArg (i : Nat) : PR 1:=listArgPR i (.proj 0)
def rowK1Code : PR 1:=k1Code (rowArg 0) (rowArg 1)
def rowK2Code : PR 1:=k2Code (rowArg 0) (rowArg 1) (rowArg 2)
def rowK3Code : PR 1:=k3Code (rowArg 0) (rowArg 1)

theorem lift2Value (p : PR 2) (e n a b c : Term) :
    D T Γ (graph (lift2 p) (terms4 e n a b) c) ↔ D T Γ (graph p (args2 e n) c) := by
  apply graphCompValues p pr4Inputs
  intro i
  refine Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun l=>Fin.elim0 l) j) i

theorem lift2M {M : Type} [Ops M] [Model M] (p : PR 2) (xs : Fin 4→M) :
    eval (lift2 p) xs=at2 p (xs 0) (xs 1) := by
  rw [lift2,Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.elim0 l) j) i
  · rw [pr4Inputs,Fin.cases_zero,Equations.proj];rfl
  · rw [pr4Inputs,Fin.cases_succ,Fin.cases_zero,Equations.proj];rfl

theorem axArgValidLift (i : Nat) (e n a b : Term)
    (d : D T Γ (graph (axInputGuard (heightArg i)) (args2 e n) (.num 1))) :
    D T Γ ((formValid (lift2 (axArg i))).compile (terms4 e n a b)) := by
  let p:=lift2 (axInputGuard (heightArg i))
  let q:=ltIf .zero (one formHeightLiteral (lift2 (axArg i))) (constant 1) .zero
  have h : D T Γ (graph p (terms4 e n a b) (.num 1)):=(lift2Value _ e n a b _).mpr d
  apply graphFromModelPredicateImp p q ?_ (terms4 e n a b) h
  intro M _ _ xs ha
  have hValue : eval p xs=if eval (one formHeightLiteral (lift2 (axArg i))) xs=Z then Z else O := by
    change eval (lift2 (axInputGuard (heightArg i))) xs=_
    rw [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,heightArg,at1,oneE,oneE,listArgM,Equations.proj]
    rw [lift2M,at2,axArg,listArgM]
    rfl
  rw [hValue] at ha
  have nz : eval (one formHeightLiteral (lift2 (axArg i))) xs≠Z := by
    intro he
    rw [he] at ha
    simp only [ite_true] at ha
    exact Equations.nz Z ha.symm
  have lt : eval (.zero : PR 4) xs<ₚeval (one formHeightLiteral (lift2 (axArg i))) xs:=by
    rw [Equations.zero,← pos nz]
    exact leSucc (leZ _)
  change eval (ltIf .zero (one formHeightLiteral (lift2 (axArg i))) (constant 1) .zero) xs=O
  rw [ltIfYes _ _ _ _ _ lt,constE];rfl

theorem schemaCodeReadback (res : PR 1) (f : PR 4) (e n a b c : Term)
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin 4→M,eval (lift2 (one res axInput)) xs=eval f xs)
    (hc : D T Γ (graph bodyConclusion (args2 e n) c))
    (hm : D T Γ (graph (axConclusionMatches res) (args2 e n) (.num 1))) :
    D T Γ (graph f (terms4 e n a b) c) := by
  have raw : D T Γ (graph (one res axInput) (args2 e n) c) :=
    (eqTestGraph _ _ _ _ hm).mp hc
  exact (graphFromModelEquality _ _ law _ _).mp ((lift2Value _ e n a b c).mpr raw)

theorem rowK1Model {M : Type} [Ops M] [Model M] (xs : Fin 4→M) :
    eval (lift2 (one rowK1Code axInput)) xs=eval (k1Code (lift2 (axArg 0)) (lift2 (axArg 1))) xs := by
  simp only [lift2M,at2,oneE,at1,rowK1Code,k1Code,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg]
  rfl

theorem rowK2Model {M : Type} [Ops M] [Model M] (xs : Fin 4→M) :
    eval (lift2 (one rowK2Code axInput)) xs=eval (k2Code (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2))) xs := by
  simp only [lift2M,at2,oneE,at1,rowK2Code,k2Code,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg]
  rfl

theorem rowK3Model {M : Type} [Ops M] [Model M] (xs : Fin 4→M) :
    eval (lift2 (one rowK3Code axInput)) xs=eval (k3Code (lift2 (axArg 0)) (lift2 (axArg 1))) xs := by
  simp only [lift2M,at2,oneE,at1,rowK3Code,k3Code,code2,code1,pairE,constE,rowArg,listArgM,Equations.proj,axArg]
  rfl

theorem rowK1Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 0) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨0,by decide⟩ 2 [heightArg 0,heightArg 1] (constant 1) rowK1Code rfl (args2 e n) ok tag
  have vp:=axArgValidLift 0 e n a b (facts.heights _ (by simp))
  have vq:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have d:=computedK1 h (lift2 (axArg 0)) (lift2 (axArg 1)) (.proj 2) (.proj 3) (terms4 e n a b) vp vq
  have g:=schemaCodeReadback rowK1Code _ e n a b c (fun _ _ _ xs=>rowK1Model xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

theorem rowK2Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 1) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨1,by decide⟩ 3 [heightArg 0,heightArg 1,heightArg 2] (constant 1) rowK2Code rfl (args2 e n) ok tag
  have vp:=axArgValidLift 0 e n a b (facts.heights _ (by simp))
  have vq:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have vr:=axArgValidLift 2 e n a b (facts.heights _ (by simp))
  have d:=computedK2 h (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2)) (.proj 2) (.proj 3) (terms4 e n a b) vp vq vr
  have g:=schemaCodeReadback rowK2Code _ e n a b c (fun _ _ _ xs=>rowK2Model xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

theorem rowK3Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 2) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨2,by decide⟩ 2 [heightArg 0,heightArg 1] (constant 1) rowK3Code rfl (args2 e n) ok tag
  have vp:=axArgValidLift 0 e n a b (facts.heights _ (by simp))
  have vq:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have d:=computedK3 h (lift2 (axArg 0)) (lift2 (axArg 1)) (.proj 2) (.proj 3) (terms4 e n a b) vp vq
  have g:=schemaCodeReadback rowK3Code _ e n a b c (fun _ _ _ xs=>rowK3Model xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

#print axioms rowK1Truth
#print axioms rowK2Truth
#print axioms rowK3Truth
end L2Logic.CodedOmega.Literal.L2Transfer
