import GradedClockArithmetic.ClosedOpening.ModelPoolMembership

/-! Exact closure check in an arbitrary model, with a finite source
plan and its literal numerical fields. This gives monotonicity under
extension of the actual prior-row membership test. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] {B : Nat → M → Prop}

def rowBox (x : M) := G (G x)
def poolData (x : M) := G (args (rowBox x))
def rowInput (x prior : M) : Fin 1 → M := Aperture.PRA.push (pairN x prior) Fin.elim0

theorem checkedModel (q : Plan) (x prior : M) :
    eval (checkedPR q) (rowInput x prior) = O ↔
      F (poolData x) = lit q.pool.length ∧ q.base = true ∧
      lit q.depth = S (F x) ∧ F (G x) = lit (formEncode q.goal) ∧
      PoolMatches (F x) prior q.pool (G (poolData x)) := by
  let s := rowInput x prior
  have lenEq : eval (left (right envField)) s = F (poolData x) := by
    simp only [envField,rootRow,s,rowInput,rowBox,poolData,args,clock_model,pra_eval,
      Aperture.PRA.push,Fin.cases_zero,fstPair]
  have ageEq : eval (left rootRow) s = F x := by
    simp only [rootRow,s,rowInput,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
  have bodyEq : eval (left (right rootRow)) s = F (G x) := by
    simp only [rootRow,s,rowInput,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
  have priorEq : eval (right (.proj 0 : E)) s = prior := by
    simp only [s,rowInput,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,sndPair]
  have valuesEq : eval (right (right envField)) s = G (poolData x) := by
    simp only [envField,rootRow,s,rowInput,rowBox,poolData,args,clock_model,pra_eval,
      Aperture.PRA.push,Fin.cases_zero,fstPair]
  change eval (checkedPR q) s = O ↔ _
  rw [checkedPR,eqvE,constE,constE,lenEq]
  change eqv (F (poolData x)) (lit q.pool.length) (eval (insidePR q) s) Z = O ↔ _
  rw [eqvOneAnd]
  by_cases b : q.base = true
  · rw [insidePR,ite_eq_left b,eqvE,constE,incE,constE,ageEq,show (lit 0:M)=Z from rfl,eqvOneAnd]
    rw [eqvE,constE,constE,bodyEq,show (lit 0:M)=Z from rfl,eqvOneAnd,poolCheckExact,ageEq,priorEq,valuesEq]
    simp [b,eq_comm]
  · rw [insidePR,ite_eq_right b,constE]
    change _ ∧ Z = O ↔ _
    exact iff_of_false (fun e => Equations.nz _ e.2.symm) (fun e => b e.2.1)

theorem closureModel (n d : Nat) (x prior : M) :
    at2 (Fold.closurePR n d) x prior = O ↔
      tag (rowBox x) = lit 4 ∧ G (rowBox x) = Z ∧
      ∃ q ∈ roster n d, F (args (rowBox x)) = lit (planEncode q) ∧
        F (poolData x) = lit q.pool.length ∧ q.base = true ∧
        lit q.depth = S (F x) ∧ F (G x) = lit (formEncode q.goal) ∧
        PoolMatches (F x) prior q.pool (G (poolData x)) := by
  let s := rowInput x prior
  rw [Fold.closureCode_eq,←lookupClosureEq]
  unfold at2
  rw [eqvE,oneE,pairE,constE,Equations.zero,Equations.proj,Equations.proj]
  change eqv (eval (lookupClosurePR n d) s) O O Z = O ↔ _
  rw [eqvOneAnd]
  simp only [and_true]
  have tagEq : eval (left (left (right (right rootRow)))) s = tag (rowBox x) := by
    simp only [rootRow,s,rowInput,rowBox,tag,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
  have cacheEq : eval (right (right (right rootRow))) s = G (rowBox x) := by
    simp only [rootRow,s,rowInput,rowBox,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
  have planEq : eval (left envField) s = F (args (rowBox x)) := by
    simp only [envField,rootRow,s,rowInput,rowBox,args,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
  rw [lookupClosurePR,eqvE,constE,constE,tagEq]
  change eqv (tag (rowBox x)) (lit 4) _ Z = O ↔ _
  rw [eqvOneAnd,chooseE,constE,cacheEq]
  change _ ∧ cond (G (rowBox x))
    (eval (FiniteDispatch.select planEncode checkedPR (left envField) (roster n d)) s) Z = O ↔ _
  by_cases cache : G (rowBox x) = Z
  · rw [cache,condZ]
    simp only [true_and]
    apply and_congr_right'
    by_cases seen : ∃ q ∈ roster n d, F (args (rowBox x)) = lit (planEncode q)
    · obtain ⟨q,hq,e⟩ := seen
      rw [ModelBuild.hit (fun h => planEncode_inj h) checkedPR (left envField) s (planEq.trans e) hq]
      change eval (checkedPR q) (rowInput x prior) = O ↔ _
      rw [checkedModel]
      constructor
      · intro h; exact ⟨q,hq,e,h⟩
      · rintro ⟨p,hp,ep,h⟩
        have same : p = q := planEncode_inj (Packed.litInjective _ _ (ep.symm.trans e))
        simpa only [same] using h
    · rw [ModelBuild.miss planEncode checkedPR (left envField) s
      (ts:=roster n d) (fun q hq e => seen ⟨q,hq,planEq.symm.trans e⟩)]
      exact iff_of_false (fun h => Equations.nz _ h.symm) (by rintro ⟨q,hq,e,_⟩; exact seen ⟨q,hq,e⟩)
  · rw [condNZ cache]
    constructor
    · rintro ⟨_,h⟩; exact False.elim (Equations.nz _ h.symm)
    · rintro ⟨_,e,_⟩; exact False.elim (cache e)

theorem closureMonotone (n d : Nat) (x old new : M)
    (inc : ∀ p, at2 Fold.memPR p old = O → at2 Fold.memPR p new = O)
    (h : at2 (Fold.closurePR n d) x old = O) : at2 (Fold.closurePR n d) x new = O := by
  obtain ⟨ht,hc,q,hq,hp,hl,hb,ha,hg,hcap⟩ := (closureModel n d x old).mp h
  exact (closureModel n d x new).mpr ⟨ht,hc,q,hq,hp,hl,hb,ha,hg,poolMonotone inc hcap⟩

#print axioms checkedModel
#print axioms closureModel
#print axioms closureMonotone
end Aperture.Graded.Port.Numerical.FoldModel
