import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetListModel

/-! Exact common-prefix and leading-block arithmetic for CNF words.
No ordinal well-foundedness is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def prefixSlotCheck : PR 2 :=
  let a:=two (iterate tails) (.proj 0) (one first (.proj 1))
  let b:=two (iterate tails) (.proj 0) (one second (.proj 1))
  let t:PR 2:=constant 1
  chooseZero a .zero (chooseZero b .zero (eqIf (hd a) (hd b) t .zero))

def prefixCheck : PR 2 := every prefixSlotCheck
def prefixMTest (k a b:M):=at2 prefixCheck k (pairN a b)

theorem prefixSlotCheckIff (i a b:M):
    at2 prefixSlotCheck i (pairN a b)=O ↔
      drop i a≠Z∧drop i b≠Z∧slot i a=slot i b:=by
  unfold at2 prefixSlotCheck
  simp only [chooseE,twoE,iterE,oneE,Equations.proj,Equations.zero,eqIfE',headE,constE]
  change cond (drop i (F (pairN a b))) Z (cond (drop i (G (pairN a b))) Z
    (if slot i (F (pairN a b))=slot i (G (pairN a b)) then O else Z))=O ↔ _
  rw [fstPair,sndPair]
  by_cases h:drop i a=Z
  · rw [h,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ h]
    by_cases g:drop i b=Z
    · rw [g,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [condNZ g]
      by_cases eq:slot i a=slot i b <;> simp [h,g,eq,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem prefixMTestIff (k a b:M):
    prefixMTest k a b=O↔∀ i:M,i<ₚk→drop i a≠Z∧drop i b≠Z∧slot i a=slot i b:=by
  unfold prefixMTest prefixCheck
  rw [everyIff];exact ⟨fun h i hi=>(prefixSlotCheckIff _ _ _).mp (h i hi),fun h i hi=>(prefixSlotCheckIff _ _ _).mpr (h i hi)⟩

theorem prefixCut (k a b:M)(h:prefixMTest k a b=O):
    lessM a b=lessM (drop k a) (drop k b):=by
  refine Model.induction (fun i=>prefixMTest i a b=O→lessM a b=lessM (drop i a) (drop i b))
    (by unfold prefixMTest lessM drop;pra_matrix) ?_ ?_ k h
  · intro _;rw [dropZ,dropZ]
  · intro i ih hi
    have all:=(prefixMTestIff _ _ _).mp hi
    have small:prefixMTest i a b=O:=(prefixMTestIff _ _ _).mpr (fun j hj=>all j (leTrans hj (leStep _)))
    have v:=all i (leR _)
    rw [ih small,dropS,dropS]
    have ac:=consParts (drop i a) v.1
    have bc:=consParts (drop i b) v.2.1
    have vh:head (drop i a)=head (drop i b):=v.2.2
    calc
      lessM (drop i a) (drop i b)=lessM (consN (head (drop i a)) (tail (drop i a)))
          (consN (head (drop i b)) (tail (drop i b))) := congrArg₂ lessM ac bc
      _ =lessM (tail (drop i a)) (tail (drop i b)) := by rw [lessCons,ite_eq_left vh]

theorem dropTailSmall (a:M)(nz:a≠Z):tail a<ₚa:=by
  rw [show a=consN (head a) (tail a) from consParts a nz]
  rw [tailCons];exact consGrows _ _

theorem dropBound (a i:M)(nz:drop i a≠Z):i<ₚa:=by
  have all:∀ k:M,drop k a≠Z→k⊕ₚdrop k a≤ₚa:=by
    intro k
    refine Model.induction (fun z=>drop z a≠Z→z⊕ₚdrop z a≤ₚa) (by unfold drop LEq;pra_matrix) ?_ ?_ k
    · intro _;rw [dropZ,addZero];exact leR _
    · intro k ih live
      have before:drop k a≠Z:=by
        intro eq
        rw [dropS,eq,tailZeroM] at live
        exact live rfl
      rw [dropS,addSucc,←addS]
      exact leTrans (leAddLeft k (dropTailSmall _ before)) (ih before)
  have h:=all i nz
  have p:S i≤ₚi⊕ₚdrop i a:=by rw [←pos nz,addS];exact leSucc (leParts _ _)
  exact leTrans p h

theorem dropSelfZero (a:M):drop a a=Z:=by
  by_contra nz
  exact notLT _ (dropBound _ _ nz)

def leadSlotCheck : PR 2 :=
  let w:=two (iterate tails) (.proj 0) (one first (.proj 1))
  let e:=one second (.proj 1)
  chooseZero w .zero (eqIf (hd w) e (constant 1) .zero)
def leadCountProgram : PR 2 :=
  one pred (two (scan leadSlotCheck) (inc (.proj 0)) (pair (.proj 0) (.proj 1)))
def leadCount (a e:M):=at2 leadCountProgram a e

theorem leadSlotCheckIff (i a e:M):at2 leadSlotCheck i (pairN a e)=O↔drop i a≠Z∧slot i a=e:=by
  unfold at2 leadSlotCheck
  simp only [chooseE,twoE,iterE,oneE,Equations.proj,Equations.zero,eqIfE',headE,constE]
  change cond (drop i (F (pairN a e))) Z (if slot i (F (pairN a e))=G (pairN a e) then O else Z)=O↔_
  rw [fstPair,sndPair]
  by_cases nz:drop i a=Z
  · rw [nz,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ nz]
    by_cases eq:slot i a=e <;> simp [nz,eq,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem leadCountEq (a e:M):leadCount a e=P (at2 (scan leadSlotCheck) (S a) (pairN a e)):=by
  unfold leadCount leadCountProgram at2
  rw [oneE,predE,twoE,incE,pairE,Equations.proj,Equations.proj];rfl

theorem leadCountSpec (a e:M):
    (∀ i:M,i<ₚleadCount a e→drop i a≠Z∧slot i a=e) ∧
      ¬(drop (leadCount a e) a≠Z∧slot (leadCount a e) a=e):=by
  have bad:at2 (scan leadSlotCheck) (S a) (pairN a e)≠Z:=by
    intro z
    have h:=(scanIff (t:=leadSlotCheck)).mp z a (leR _)
    exact ((leadSlotCheckIff a a e).mp h).1 (dropSelfZero a)
  rw [leadCountEq]
  exact ⟨fun i hi=>(leadSlotCheckIff _ _ _).mp (scanLeast bad i hi),
    fun e=>(scanBad bad).2 ((leadSlotCheckIff _ _ _).mpr e)⟩

theorem leadCountPositive (a:M)(nz:a≠Z):leadCount a (head a)≠Z:=by
  intro h
  have bad:=(leadCountSpec a (head a)).2
  rw [h,dropZ] at bad
  exact bad ⟨nz,by unfold slot;rw [dropZ]⟩

#print axioms prefixCut
#print axioms leadCountSpec
#print axioms leadCountPositive
end OrdinalProperties.Goodstein.Model
