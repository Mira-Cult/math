import OrdinalAnalysisAdaptersBuchholzMathlib436.HereditaryGoodsteinCore
import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalPolynomialUpper
import Mathlib.SetTheory.Ordinal.CantorNormalForm
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Order Set ClassicalPolynomial
open scoped Ordinal
noncomputable section

def value (t : Tree Nat) : Ordinal.{0} := (toNote t).repr
theorem valueNil : value .nil=0 := rfl
theorem valueCons (a t : Tree Nat) (n : Nat) :
    value (.cons a n t)=ω^value a*((n+1:Nat):Ordinal.{0})+value t := rfl

theorem valueLtEpsilon {t : Tree Nat} (h : Legal (·<·) t) : value t<(ε₀:Ordinal.{0}) := by
  have hω:ω^ε₀=(ε₀:Ordinal.{0}):=omega0_opow_epsilon 0
  induction h with
  | nil=>exact zero_lt_one.trans (one_lt_omega0.trans (fixedOmega_lt hω))
  | @cons a t n ha ht hb hA hT=>
    rw [valueCons]
    exact fixedAddPrincipal hω (fixedMulPrincipal hω (fixedPowBelow hω hA)
      ((natCast_lt_omega0 (n+1)).trans (fixedOmega_lt hω))) hT

theorem headValueBound (a t : Tree Nat) (n : Nat) : ω^value a≤value (.cons a n t) :=
  ONote.omega0_le_oadd _ _ _

theorem legalOfValueBelow {a t : Tree Nat} (ha : Legal (·<·) a) (ht : Legal (·<·) t)
    (h : value t<ω^value a) (n : Nat) : Legal (·<·) (.cons a n t) := by
  apply Legal.cons ha ht
  cases t with
  | nil=>trivial
  | cons b m u=>
    have hb : Legal (·<·) b:=by cases ht;assumption
    apply (noteCompare hb ha).mpr
    apply (opow_lt_opow_iff_right one_lt_omega0).mp
    exact (headValueBound b u m).trans_lt h

theorem reprSurjective (a : Ordinal.{0}) (ha : a<ε₀) :
    ∃ t : Tree Nat,Legal (·<·) t ∧ value t=a := by
  induction a using WellFoundedLT.induction with
  | ind a ih=>
    by_cases az:a=0
    · exact ⟨.nil,.nil,az.symm⟩
    let e:=log ω a
    have he : e<a := by
      by_contra! h
      have hp : ω^a≤a := ((opow_le_opow_iff_right one_lt_omega0).mpr h).trans (opow_log_le_self _ az)
      exact ha.not_ge (epsilon_zero_le_of_omega0_opow_le hp)
    let r:=a%(ω^e)
    have hr : r<a := mod_opow_log_lt_self _ az
    obtain ⟨E,hE,eE⟩:=ih e he (he.trans ha)
    obtain ⟨R,hR,eR⟩:=ih r hr (hr.trans ha)
    have hc : a/(ω^e)<ω := div_opow_log_lt a one_lt_omega0
    have hcpos : 0<a/(ω^e) := div_opow_log_pos _ az
    obtain ⟨k,hk⟩:=Ordinal.lt_omega0.mp hc
    have kp:0<k := by
      by_contra! h
      have hz:k=0:=by omega
      rw [hz,Nat.cast_zero] at hk
      rw [←hk] at hcpos
      exact (lt_irrefl _ hcpos)
    let n:=k-1
    have en : n+1=k:=by omega
    have hrem : value R<ω^value E := by rw [eR,eE]; exact mod_lt _ (opow_pos _ omega0_pos).ne'
    refine ⟨.cons E n R,legalOfValueBelow hE hR hrem n,?_⟩
    rw [valueCons,eE,eR,en,←hk]
    exact div_add_mod a (ω^e)

abbrev NatGood := G (fun x y : Nat=>x<y)
instance goodWO : IsWellOrder NatGood (fun a b=>Before (·<·) a.val b.val) where
  wf:=Subrelation.wf (fun {a b} h => (noteCompare a.property b.property).mp h) (InvImage.wf (fun t : NatGood=>value t.val) Ordinal.lt_wf)
  trichotomous a b hab hba := by
    rcases Before.total (r:=fun x y : Nat=>x<y) (fun x y=>by omega) a.val b.val with e|e|e
    · exact Subtype.ext e
    · exact (hab e).elim
    · exact (hba e).elim

def goodType : Ordinal.{0}:=Ordinal.type (fun a b : NatGood=>Before (·<·) a.val b.val)

theorem intervalLe {a b : Ordinal.{0}} (f : Set.Iio a→Set.Iio b)
    (hf : ∀ x y : Set.Iio a,x.val<y.val→(f x).val<(f y).val) : a≤b := by
  by_contra! h
  exact (f ⟨b,h⟩).property.not_ge (ClassicalPolynomial.Collapse.pointBound (fun x=>(f x).val) hf ⟨b,h⟩)

theorem goodTypeExact : goodType=(ε₀:Ordinal.{0}) := by
  let r : NatGood→NatGood→Prop := fun a b=>Before (·<·) a.val b.val
  let e := Ordinal.enum r
  apply le_antisymm
  · apply intervalLe (fun x=>⟨value (e x).val,valueLtEpsilon (e x).property⟩)
    intro x y h
    exact noteBefore (e x).property (e y).property (e.map_rel_iff.mpr h)
  · let f (x : Set.Iio (ε₀:Ordinal.{0})) : NatGood :=
      ⟨Classical.choose (reprSurjective x.val x.property),(Classical.choose_spec (reprSurjective x.val x.property)).1⟩
    have hf (x : Set.Iio (ε₀:Ordinal.{0})) : value (f x).val=x.val:=(Classical.choose_spec (reprSurjective x.val x.property)).2
    apply intervalLe (fun x=>⟨Ordinal.typein r (f x),Ordinal.typein_lt_type r _⟩)
    intro x y h
    apply (Ordinal.typein_lt_typein r).mpr
    apply (noteCompare (f x).property (f y).property).mpr
    change value (f x).val<value (f y).val
    rwa [hf,hf]

#print axioms reprSurjective
#print axioms goodTypeExact
end
end OrdinalAnalysis.HereditaryGoodstein
