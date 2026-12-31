import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericCompare
set_option autoImplicit false
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)

/-- Course-of-values lexicographic comparison, with either empty-word
convention, parameterized by a finite incoming comparison table. -/
def lexBody (top : Bool) (r : PR 3) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  let a := one first n
  let b := one second n
  let yes := inc (.zero : PR 4)
  chooseZero a (chooseZero b .zero (if top then .zero else yes))
    (chooseZero b (if top then yes else .zero)
      (eqIf (hd a) (hd b) (tableLookup n (pair (tl a) (tl b)) w)
        (three r p (hd a) (hd b))))

def lexPR (top : Bool) (r : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let n := pair (.proj 1 : PR 3) (.proj 2)
  four (lexBody top r) n (three (table2PR (lexBody top r)) n p .zero) p .zero

namespace ModelSyntax
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def lex (top : Bool) (r : PR 3) (p a b : M) := at3 (lexPR top r) p a b

theorem lexCourse (top : Bool) (r : PR 3) (p a b : M) :
    lex top r p a b=course2M (lexBody top r) (pairN a b) p Z := by
  unfold lex lexPR at3 course2M
  rw [fourE,threeE,pairE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,Equations.zero]
  rfl

set_option linter.unusedSimpArgs false in
theorem lexZeroLeft (top : Bool) (r : PR 3) (p b : M) :
    lex top r p Z b=if top=false ∧ b≠Z then O else Z := by
  rw [lexCourse]
  unfold course2M at4 lexBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,condZ]
  by_cases h:b=Z
  · rw [h,condZ,Equations.zero]
    simp
  · rw [condNZ h]
    cases top <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,not_false_eq_true,
      h,ne_eq,true_and,false_and,incE,Equations.zero,O]

set_option linter.unusedSimpArgs false in
theorem lexZeroRight (top : Bool) (r : PR 3) (p a : M) :
    lex top r p a Z=if top=true ∧ a≠Z then O else Z := by
  by_cases h:a=Z
  · subst a
    simp [lexZeroLeft]
  · rw [lexCourse]
    unfold course2M at4 lexBody
    simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,condZ]
    rw [condNZ h]
    cases top <;> simp only [Bool.false_eq_true,ite_false,ite_true,not_false_eq_true,h,ne_eq,true_and,false_and,incE,Equations.zero,O]

set_option linter.unusedSimpArgs false in
theorem lexCons (top : Bool) (r : PR 3) (p a b t u : M) :
    lex top r p (consN a t) (consN b u)=
      if a=b then lex top r p t u else at3 r p a b := by
  rw [lexCourse]
  unfold course2M at4 lexBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,consN,condS]
  rw [eqIfE']
  simp only [headE,tailE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,fstPair,sndPair,
    head,tail,predS]
  by_cases e:a=b
  · rw [ite_eq_left e,ite_eq_left e,tableLookupM]
    simp only [pairE,tailE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,show (1:Fin 4)=Fin.succ 0 by rfl,Fin.cases_succ,fstPair,sndPair,tail,predS]
    change slot (P (pairN (consN a t) (consN b u))⊖ₚpairN t u)
      (table2M (lexBody top r) (pairN (consN a t) (consN b u)) p Z)=lex top r p t u
    rw [table2Entry _ _ _ _ _ (pairStrict (consGrows a t) (consGrows b u))]
    exact (lexCourse top r p t u).symm
  · rw [ite_eq_right e,ite_eq_right e,threeE]
    simp only [headE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
      show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,fstPair,sndPair,head,predS]
#print axioms lexZeroLeft
#print axioms lexZeroRight
#print axioms lexCons
end ModelSyntax
end ClassicalBuchholz.DecoratedWordNumeric
