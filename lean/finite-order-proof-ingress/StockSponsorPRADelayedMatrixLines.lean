import StockSponsorPRADelayedMatrixInputs
/-!
**Search terms** · anchored induction | EqSubst | QF invariant | Matrix.low | arithmetic covariance | checked lines | weakening
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockNatMatrixCov (Cell)
open Static (Rep)
open StockModelEmptyGuardRoster (binary_m)
variable {X : Type} {u : X → Nat} {g : X → Cell}
variable {D H C : M}

def twist (p : M) := pairN (F (G p)) (pairN (F p) (lnSymM (G (G p))))

theorem twist_eval (p : Rep u g) (z : M) :
    at1 p.Matrix_twist.out.pr z = twist (at1 p.out.pr z) := by
  simp only [Rep.Matrix_twist,id,Rep.Cell_mk,Rep_pair_M,Rep.Cell_l,Rep.Cell_r,
    Rep.Cell_across,Rep.fieldsCell,Rep_first_M,Rep_second_M,Rep.Line_sym,args1_M]
  rfl

theorem flip_cell (p w : M) :
    at2 (Static.binary twists) p w = twist p := by
  rw [binary_m,twists,twist_eval,Rep.item,Calc_fst_M,Calc_input_M,fstPair]

def basis (x k : M) := pairN x (pairN x (pairN k (lnReflM x)))

def BasisOK (C x p : M) :=
  F p = x ∧ Linked.Support C (F (G p)) x (G (G (G p))) ∧
    memM (sPosM (isNat (F (G p)))) C = O

def CellOK (C x y p : M) :=
  BasisOK C x (F p) ∧ BasisOK C y (F (G p)) ∧
  lineCheckM (G (G p)) C = O ∧ lineEndsM (G (G p)) = pairN x y

variable {x y p : M}

theorem BasisOK.weaken (h : BasisOK C x p) (k : Keeps C H) : BasisOK H x p :=
  ⟨h.1,support_keep k h.2.1,k.mem h.2.2⟩

theorem CellOK.weaken (h : CellOK C x y p) (k : Keeps C H) : CellOK H x y p :=
  ⟨h.1.weaken k,h.2.1.weaken k,line_weaken k _ h.2.2.1,h.2.2.2⟩

theorem CellOK.flip (h : CellOK C x y p) : CellOK C y x (twist p) := by
  unfold CellOK twist
  rw [fstPair,sndPair,fstPair,sndPair]
  obtain ⟨u,e⟩ := lineCheck_sym _ _ h.2.2.1
  rw [e,h.2.2.2,fstPair,sndPair]
  exact ⟨h.2.1,h.1,u,rfl⟩

theorem self_ok (k : M) (h : memM (sPosM (isNat x)) C = O) : CellOK C x x (self x k) := by
  simp only [CellOK,BasisOK,self,fstPair,sndPair]
  exact ⟨⟨trivial,.inl rfl,h⟩,⟨trivial,.inl rfl,h⟩,lineCheck_refl x C⟩

#print axioms line_weaken
#print axioms flip_cell
#print axioms CellOK.flip
#print axioms self_ok
end StockSponsor.PRA.Delayed.Covariance
