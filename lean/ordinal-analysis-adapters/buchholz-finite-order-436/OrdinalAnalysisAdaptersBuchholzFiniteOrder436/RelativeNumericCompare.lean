import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullParamModel
set_option autoImplicit false
namespace ClassicalBuchholz.RelativeNumeric
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)
def body (r : PR 3) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  let a := one first n
  let b := one second n
  let a' := one pred a
  let b' := one pred b
  let i := one first a'
  let j := one first b'
  let x := one first (one second a')
  let y := one first (one second b')
  let t := one second (one second a')
  let u := one second (one second b')
  let yes := inc (.zero : PR 4)
  chooseZero a (chooseZero b .zero yes)
    (chooseZero b .zero
      (ltIf i j yes
        (eqIf i j (eqIf x y (tableLookup n (pair t u) w)
          (chooseZero i (three r p x y) (tableLookup n (pair x y) w))) .zero)))
def comparePR (r : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let n := pair (.proj 1 : PR 3) (.proj 2)
  four (body r) n (three (table2PR (body r)) n p .zero) p .zero

namespace ModelSyntax
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def compare (r : PR 3) (p a b : M) := at3 (comparePR r) p a b
theorem compareCourse (r : PR 3) (p a b : M) :
    compare r p a b=course2M (body r) (pairN a b) p Z := by
  unfold compare comparePR at3 course2M
  rw [fourE,threeE,pairE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,Equations.zero]
  rfl

theorem compareZeroLeft (r : PR 3) (p b : M) :
    compare r p Z b=if b=Z then Z else O := by
  rw [compareCourse]
  unfold course2M at4 body
  simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,condZ]
  by_cases h:b=Z
  · rw [h,condZ,Equations.zero]
    simp
  · rw [condNZ h,incE,Equations.zero]
    simp [h,O]

theorem compareZeroRight (r : PR 3) (p a : M) : compare r p a Z=Z := by
  by_cases h:a=Z
  · simp [h,compareZeroLeft]
  · rw [compareCourse]
    unfold course2M at4 body
    simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,condZ]
    rw [condNZ h,Equations.zero]

theorem ltIfM {n : Nat} (a b u v : PR n) (xs : Fin n→M) :
    eval (ltIf a b u v) xs=if eval a xs<ₚeval b xs then eval u xs else eval v xs := by
  by_cases h:eval a xs<ₚeval b xs
  · rw [ite_eq_left h,ltIfYes _ _ _ _ _ h]
  · have le:eval b xs≤ₚeval a xs := by
      rcases leOrLt (eval b xs) (eval a xs) with hl|hl
      · exact hl
      · exact (h hl).elim
    rw [ite_eq_right h,ltIfNo _ _ _ _ _ le]

theorem compareNode (r : PR 3) (p i j a b t u : M) :
    compare r p (node i a t) (node j b u)=if i<ₚj then O else if i=j then
      if a=b then compare r p t u else if i=Z then at3 r p a b else compare r p a b else Z := by
  rw [compareCourse]
  unfold course2M at4 body
  simp only [chooseE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,fstPair,sndPair,node,condS]
  rw [ltIfM]
  simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair]
  by_cases h:i<ₚj
  · rw [ite_eq_left h,ite_eq_left h,incE,Equations.zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases e:i=j
    · subst j
      rw [ite_eq_left rfl,eqIfSame _ _ _ _ _ (by simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair])]
      by_cases e':a=b
      · subst b
        rw [ite_eq_left rfl,eqIfSame _ _ _ _ _ (by simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair]),tableLookupM]
        simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair,pairE]
        change slot (P (pairN (node i a t) (node i a u))⊖ₚpairN t u)
          (table2M (body r) (pairN (node i a t) (node i a u)) p Z)=compare r p t u
        rw [table2Entry _ _ _ _ _ (pairStrict (nodeTail i a t) (nodeTail i a u))]
        exact (compareCourse r p t u).symm
      · rw [ite_eq_right e',eqIfDiff]
        · rw [chooseE]
          simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair]
          by_cases iz:i=Z
          · rw [iz,condZ,ite_eq_left rfl,threeE]
            simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_succ,Fin.cases_zero,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,predE,predS,fstPair,sndPair]
          · rw [condNZ iz,ite_eq_right iz,tableLookupM]
            simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair,pairE]
            change slot (P (pairN (node i a t) (node i b u))⊖ₚpairN a b)
              (table2M (body r) (pairN (node i a t) (node i b u)) p Z)=compare r p a b
            rw [table2Entry _ _ _ _ _ (pairStrict (nodeArg i a t) (nodeArg i b u))]
            exact (compareCourse r p a b).symm
        · simpa only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair] using e'
    · rw [ite_eq_right e,eqIfDiff]
      · exact Equations.zero _
      · simpa only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,sndPair] using e
#print axioms compareNode
end ModelSyntax
end ClassicalBuchholz.RelativeNumeric

