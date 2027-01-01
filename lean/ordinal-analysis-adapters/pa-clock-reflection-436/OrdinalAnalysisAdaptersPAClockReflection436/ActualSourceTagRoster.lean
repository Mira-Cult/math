import OrdinalAnalysisAdaptersPAModel436.PACertificateConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem selectorOutsideZero (ts:List Nat)(p s:M)(h:∀t∈ts,F p≠lit t):
    eval (select ts) (vec p s)=Z:=by
  induction ts with
  | nil=>rw [select,Equations.zero]
  | cons t ts ih=>
    unfold select
    rw [eqIfE',oneE,Equations.proj,fE,constE]
    change (if F p=lit t then _ else _)=Z
    rw [ite_eq_right (h t (by simp))]
    exact ih (fun j hj=>h j (by simp [hj]))

/-- Admitted original canonical proof data cannot contain an
unrecognized inference tag, including in arbitrary PRA models.
The proof is the literal finite selector's zero fallback, not a
metatheoretic enumeration of standard proof objects. -/
theorem acceptedSourceTag {p f:M}(h:VProof p f):∃ t:Nat,t<19∧F (G p)=lit t:=by
  by_cases ok:∃ t:Nat,t<19∧F (G p)=lit t
  · exact ok
  · exfalso
    have miss:∀ t∈List.range 19,F (G p)≠lit t:=fun t ht eq=> ok ⟨t,List.mem_range.mp ht,eq⟩
    have empty:at1 rows (G p)=Z:=by
      rw [rows,courseExact]
      unfold at2 step
      exact selectorOutsideZero _ _ _ miss
    have read:=proofRead h
    rw [empty] at read
    have q:=congrArg F read.2.1
    rw [fstZ,fstPair] at q
    exact read.1 q.symm

#print axioms acceptedSourceTag
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
