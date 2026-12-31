import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzTagsModel

/-! Literal object-PRA reification of the exact finite-ID principal
pair crossing arithmetic matrix. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object

def litTm : Nat→Tm
  | 0=>.zero
  | n+1=>.succ (litTm n)

def packTm : List Tm → Tm
  | []=>.zero
  | x::xs=>.succ (.two pairPR x (packTm xs))

def tagTm (tag : Nat) (xs : List Tm) : Tm :=
  .two (extendedCheckPR prefixOtherPR) (litTm tag) (packTm xs)

def tagFm (tag : Nat) (xs : List Tm) : Fm := .eq (tagTm tag xs) (.succ .zero)

/-- Free variable order t,u,p,q. This is the exact numeric matrix
under the four universal binders of pairCrossStatement. -/
def pairCrossMatrix (i j : Nat) : Fm :=
  .imp (tagFm 12 [litTm i,.var 0,.var 2])
    (.imp (tagFm 12 [litTm j,.var 1,.var 3])
      (tagFm 2 [.var 3,.var 2]).neg)

variable {M : Type} [Ops M] [Aperture.PRA.Model M]

omit [Aperture.PRA.Model M] in
theorem litTmVal (ν : Nat→M) (n : Nat) : (litTm n).val ν=lit n := by
  induction n with
  | zero => exact Tm.valZero ν
  | succ n ih =>
    rw [litTm,Tm.valSucc,ih]
    rfl

private theorem pairPRM (x y : M) : at2 pairPR x y=pairN x y := by
  unfold at2 pairPR
  rw [pairE,Equations.proj,Equations.proj]
  rfl

theorem packTmCons (ν : Nat→M) (t : Tm) (xs : List Tm) :
    (packTm (t::xs)).val ν=consN (t.val ν) ((packTm xs).val ν) := by
  rw [packTm,Tm.valSucc,Tm.valTwo,pairPRM]
  rfl

omit [Aperture.PRA.Model M] in
theorem tagTmVal (ν : Nat→M) (tag : Nat) (xs : List Tm) :
    (tagTm tag xs).val ν=at2 (extendedCheckPR prefixOtherPR) (lit tag) ((packTm xs).val ν) := by
  rw [tagTm,Tm.valTwo,litTmVal]

omit [Aperture.PRA.Model M] in
theorem packTmNil (ν : Nat→M) : (packTm []).val ν=Z := Tm.valZero ν
omit [Aperture.PRA.Model M] in
theorem varTmVal (ν : Nat→M) (i : Nat) : (Tm.var i).val ν=ν i := by rw [Tm.val]

theorem pairCrossMatrixModel (ν : Nat→M) (i j : Nat) (hij : i<j) :
    (pairCrossMatrix i j).holds ν := by
  unfold pairCrossMatrix tagFm
  simp only [Fm.holds,Fm.neg,tagTmVal,packTmCons,packTmNil,litTmVal,Tm.valSucc,Tm.valZero,varTmVal] 
  exact pairCrossModel i j hij (ν 0) (ν 1) (ν 2) (ν 3)

theorem pairCrossDerives (i j : Nat) (hij : i<j) :
    Aperture.PRA.Object.Derives plain [] (pairCrossMatrix i j) := by
  apply complete
  intro M o m _ ν _
  exact pairCrossMatrixModel ν i j hij

#print axioms pairCrossDerives
end ParameterFreeReaders.ObjectID.PRAModel
