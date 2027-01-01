import OrdinalAnalysisAdaptersPAClockReflection436.SequentMembership
import OrdinalAnalysisAdaptersPAClockReflection436.CNFPlusModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem memberZero (p:M):¬member p Z := by rw [memberExact,deleteZero]; exact fun h=>h rfl
def memberDeleteCheck : PR 2 :=
  let w:=PR.proj (0:Fin 2)
  let a:=one first (.proj 1)
  let p:=one second (.proj 1)
  let rhs:=eqIf (two memberPR' a w) (constant 1) (eqIf a p .zero (constant 1)) .zero
  eqIf (two memberPR' a (two deletePR w p)) rhs (constant 1) .zero
theorem memberDeleteCheckExact (w a p:M):at2 memberDeleteCheck w (pairN a p)=O↔
    (member a (deleteM p w)↔member a w∧a≠p) := by
  unfold memberDeleteCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE,Equations.zero]

  change (if at2 memberPR' (F (pairN a p)) (deleteM (G (pairN a p)) w)=
    (if member (F (pairN a p)) w then if F (pairN a p)=G (pairN a p) then Z else O else Z) then O else Z)=O↔_
  simp only [fstPair,sndPair]
  have range (a w:M):at2 memberPR' a w=Z∨at2 memberPR' a w=O := by
    unfold memberPR' at2
    simp only [eqIfE',twoE,Equations.proj,constE,Equations.zero]
    split
    · exact .inl rfl
    · exact .inr rfl
  have nz:(Z:M)≠O:=fun h=>Equations.nz _ h.symm
  have hh:member a (deleteM p w)↔at2 memberPR' a (deleteM p w)=O:=Iff.rfl
  rw [hh]
  by_cases e:a=p
  · subst a
    rcases range p (deleteM p w) with z|o <;> by_cases h:member p w <;> simp [*,nz,Ne.symm nz]
  · rcases range a (deleteM p w) with z|o <;> by_cases h:member a w <;> simp [*,nz,Ne.symm nz]
theorem memberDelete (w a p:M):member a (deleteM p w)↔member a w∧a≠p := by
  apply (memberDeleteCheckExact w a p).mp
  apply strongBool memberDeleteCheck (pairN a p)
  intro w ih
  apply (memberDeleteCheckExact w a p).mpr
  rcases splitWord w with e|⟨b,r,e⟩
  · rw [e,deleteZero];simp [memberZero]
  · have hr:member a (deleteM p r)↔member a r∧a≠p:=
      (memberDeleteCheckExact r a p).mp (ih r (e ▸ consGrows b r))
    rw [e,deleteCons,memberCons]
    by_cases bq:b=p
    · rw [ite_eq_left bq,hr,bq]
      constructor
      · intro h;exact ⟨.inr h.1,h.2⟩
      · intro h;exact ⟨h.1.resolve_left (fun e=>h.2 e.symm),h.2⟩
    · rw [ite_eq_right bq,memberCons,hr]
      constructor
      · rintro (e|h)
        · exact ⟨.inl e,fun ae=>bq (e.trans ae)⟩
        · exact ⟨.inr h.1,h.2⟩
      · rintro ⟨e|h,k⟩
        · exact .inl e
        · exact .inr ⟨h,k⟩

def memberAppendCheck : PR 2 :=
  let w:=PR.proj (0:Fin 2)
  let a:=one first (.proj 1)
  let v:=one second (.proj 1)
  let rhs:=eqIf (two memberPR' a w) (constant 1) (constant 1) (two memberPR' a v)
  eqIf (two memberPR' a (two appendPR w v)) rhs (constant 1) .zero
theorem memberAppendCheckExact (w a v:M):at2 memberAppendCheck w (pairN a v)=O↔
    (member a (appendM w v)↔member a w∨member a v) := by
  unfold memberAppendCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if at2 memberPR' (F (pairN a v)) (appendM w (G (pairN a v)))=
    (if member (F (pairN a v)) w then O else at2 memberPR' (F (pairN a v)) (G (pairN a v))) then O else Z)=O↔_
  simp only [fstPair,sndPair]
  have range (a w:M):at2 memberPR' a w=Z∨at2 memberPR' a w=O := by
    unfold memberPR' at2
    simp only [eqIfE',twoE,Equations.proj,constE,Equations.zero]
    split
    · exact .inl rfl
    · exact .inr rfl
  have nz:(Z:M)≠O:=fun h=>Equations.nz _ h.symm
  rcases range a (appendM w v) with z|o <;> rcases range a v with x|y
  all_goals
    have h1:member a (appendM w v)↔at2 memberPR' a (appendM w v)=O:=Iff.rfl
    have h2:member a v↔at2 memberPR' a v=O:=Iff.rfl
    rw [h1,h2]
    by_cases h:member a w <;> simp [*,nz,Ne.symm nz]
theorem memberAppend (w a v:M):member a (appendM w v)↔member a w∨member a v := by
  apply (memberAppendCheckExact w a v).mp
  apply strongBool memberAppendCheck (pairN a v)
  intro w ih
  apply (memberAppendCheckExact w a v).mpr
  rcases splitWord w with e|⟨b,r,e⟩
  · rw [e,appendZero];simp [memberZero]
  · have hr:member a (appendM r v)↔member a r∨member a v:=
      (memberAppendCheckExact r a v).mp (ih r (e ▸ consGrows b r))
    rw [e,appendCons,memberCons,memberCons,hr]
    exact or_assoc.symm
#print axioms memberDelete
#print axioms memberAppend
end PALogic.Spec.PA.Signed
