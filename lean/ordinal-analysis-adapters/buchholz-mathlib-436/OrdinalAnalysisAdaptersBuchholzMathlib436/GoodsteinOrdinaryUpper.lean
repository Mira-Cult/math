import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinBuchholzUpper
import OrdinalAnalysisAdaptersBuchholzMathlib436.UBoundary
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
open Ordinal ClassicalBuchholz
noncomputable section

instance oneWO : IsWellOrder OneArg (@cutLT 1) where
  wf := cutWF 1
  trichotomous a b h k := by
    rcases trichotomy a.val b.val with e|e|e
    · exact (h e).elim
    · exact Subtype.ext e
    · exact (k e).elim

abbrev oneType : Ordinal.{0}:=Ordinal.type (@cutLT 1)
def oneEnum := Ordinal.enum (@cutLT 1)

theorem oneEnumStrict (x y : Set.Iio oneType) (h : x.val<y.val) :
    cutLT (oneEnum x) (oneEnum y) := oneEnum.map_rel_iff.mpr h

def liftGood (g : G (fun x y : Set.Iio oneType=>x.val<y.val)) : GOne :=
  ⟨map oneEnum g.val,Legal.map oneEnum oneEnumStrict g.property⟩

def oneCollapse : GCollapse oneType where
  theta g:=oneEnum.symm (encTheta (liftGood g))
  support_lt g x h:=by
    apply oneEnum.map_rel_iff.mp
    rw [oneEnum.apply_symm_apply]
    apply encSupportLT
    change oneEnum x∈support (map oneEnum g.val)
    rw [mapSupport]
    exact List.mem_map_of_mem h
  comparison l m h hs:=by
    apply oneEnum.map_rel_iff.mp
    rw [oneEnum.apply_symm_apply,oneEnum.apply_symm_apply]
    apply encCompareLT (Before.map oneEnum oneEnumStrict h)
    intro x hx
    change x∈support (map oneEnum l.val) at hx
    rw [mapSupport] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    have h':=oneEnumStrict y (oneEnum.symm (encTheta (liftGood m))) (hs y hy)
    rwa [oneEnum.apply_symm_apply] at h'

def oneFresh (a : OneArg) : FreshCut 1 :=
  ⟨D 0 a.val,fresh_exact_syntax.mpr ⟨⟨a.property.1,.index (by decide)⟩,
      ⟨by decide,a.property.2,trivial⟩⟩⟩

theorem oneType_le : oneType≤bachmannHoward := by
  apply UBoundary.interval_le (fun x=>⟨value 1 (oneFresh (oneEnum x)).val,fresh_value_lt (by decide) _⟩)
  intro x y h
  apply (fresh_compare (oneFresh (oneEnum x)) (oneFresh (oneEnum y))).mp
  exact LT.arg (oneEnumStrict x y h)

theorem a4Upper : ∃ o : Ordinal.{0}, o≤bachmannHoward ∧ Nonempty (A4Collapse o) :=
  ⟨oneType,oneType_le,⟨oneCollapse.toA4⟩⟩
#print axioms oneCollapse
#print axioms a4Upper
end
end OrdinalAnalysis.HereditaryGoodstein
