import GradedClockArithmetic.ClosedOpening.ModelPrior

/-! The literal stored-closure local check recovers the finite plan
and individual earlier certificates from arbitrary model fields. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def samePR : PR 2 := eqIf (.proj 0) (.proj 1) (constant 1) .zero

theorem sameRead (x y : M) : at2 samePR x y = O ↔ x = y := by
  unfold at2 samePR
  rw [eqvE,constE,Equations.zero,Equations.proj,Equations.proj]
  change eqv x y O Z = O ↔ x = y
  by_cases e : x = y
  · rw [eqvHit _ _ e]
    exact iff_of_true rfl e
  · rw [eqvMiss _ _ e]
    exact iff_of_false (fun h => Equations.nz _ h.symm) e

theorem memEarlier (n d : Nat) (p t : M) (hv : verify n d t = O)
    (h : at2 Fold.memPR p t = O) :
    ∃ u, u ≤ₚ t ∧ certified n d p u := by
  change at2 (Fold.anyPR samePR) p t = O at h
  obtain ⟨u,_,hle,_,hcheck,hcert⟩ := priorWitness n d samePR p t hv h
  rw [(sameRead _ _).mp hcheck]
  exact ⟨u,hle,hcert⟩

def poolCheck (age prior : E) : List Entry → E → E
  | [], xs => chooseZero xs (constant 1) (constant 0)
  | .dead :: es, xs => chooseZero xs (constant 0) (poolCheck age prior es (tl xs))
  | .val (.fold b) :: es, xs =>
    let child := pair age (pair (constant (formEncode b)) (hd xs))
    chooseZero xs (constant 0)
      (eqIf (two Fold.memPR child prior) (constant 1) (poolCheck age prior es (tl xs)) (constant 0))
  | _ :: _, _ => constant 0

theorem poolCheckEq (age prior : E) (es : List Entry) (xs : E) :
    poolCheck age prior es xs = Fold.poolCheckCode age prior es xs := by
  induction es generalizing xs with
  | nil => exact (Fold.poolCheckCode_nil _ _ _).symm
  | cons e es ih =>
    cases e with
    | dead => rw [poolCheck,Fold.poolCheckCode_dead,ih]
    | port => simp [poolCheck,Fold.poolCheckCode_other]
    | val a =>
      cases a <;> simp [poolCheck,Fold.poolCheckCode_fold,Fold.poolCheckCode_other,ih]

def captures (n d : Nat) (age prior : M) : List Entry → M → Prop
  | [], w => w = Z
  | .dead :: es, w => ∃ x t, w = consN x t ∧ captures n d age prior es t
  | .val (.fold b) :: es, w => ∃ x t, w = consN x t ∧
      (∃ u, u ≤ₚ prior ∧ certified n d (row b age x) u) ∧ captures n d age prior es t
  | _ :: _, _ => False

theorem capturedRead (n d : Nat) (age prior xs : E) (es : List Entry) (s : Fin 1 → M)
    (hv : verify n d (eval prior s) = O)
    (ok : eval (poolCheck age prior es xs) s = O) :
    captures n d (eval age s) (eval prior s) es (eval xs s) := by
  induction es generalizing xs with
  | nil =>
    rw [poolCheck,chooseE,constE,constE] at ok
    change cond (eval xs s) O Z = O at ok
    by_cases e : eval xs s = Z
    · exact e
    · rw [condNZ e] at ok
      exact False.elim (Equations.nz _ ok.symm)
  | cons e es ih =>
    rcases splitWord (eval xs s) with h|⟨x,t,h⟩
    · cases e with
      | dead =>
        rw [poolCheck,chooseE,h,condZ,constE] at ok
        exact False.elim (Equations.nz _ ok.symm)
      | port =>
        simp only [poolCheck,constE] at ok
        exact False.elim (Equations.nz _ ok.symm)
      | val a =>
        cases a <;> simp only [poolCheck,chooseE,h,condZ,constE] at ok <;>
          exact False.elim (Equations.nz _ ok.symm)
    · have ht : eval (tl xs) s = t := by rw [tailE,h,tailCons]
      have hh : eval (hd xs) s = x := by rw [headE,h,headCons]
      cases e with
      | dead =>
        rw [poolCheck,chooseE,h,condNZ (show consN x t ≠ Z from Equations.nz _)] at ok
        exact ⟨x,t,h,ht ▸ ih _ ok⟩
      | port =>
        simp only [poolCheck,constE] at ok
        exact False.elim (Equations.nz _ ok.symm)
      | val a =>
        cases a with
        | fold b =>
          rw [poolCheck,chooseE,h,condNZ (show consN x t ≠ Z from Equations.nz _),
            eqvE,twoE,pairE,pairE,constE,hh,constE,constE] at ok
          change eqv (at2 Fold.memPR (row b (eval age s) x) (eval prior s)) O
            (eval (poolCheck age prior es (tl xs)) s) Z = O at ok
          by_cases yes : at2 Fold.memPR (row b (eval age s) x) (eval prior s) = O
          · rw [eqvHit _ _ yes] at ok
            exact ⟨x,t,h,memEarlier n d _ _ hv yes,ht ▸ ih _ ok⟩
          · rw [eqvMiss _ _ yes] at ok
            exact False.elim (Equations.nz _ ok.symm)
        | _ =>
          simp only [poolCheck,constE] at ok
          exact False.elim (Equations.nz _ ok.symm)

def rootRow : E := left (.proj 0)
def envField : E := right (left (right (right rootRow)))

def insidePR (q : Plan) : E :=
  let age := left rootRow
  let goal := left (right rootRow)
  let values := right (right envField)
  if q.base then
    eqIf (constant q.depth) (inc age)
      (eqIf (constant (formEncode q.goal)) goal
        (poolCheck age (right (.proj 0)) q.pool values) (constant 0)) (constant 0)
  else constant 0

def checkedPR (q : Plan) : E :=
  eqIf (left (right envField)) (constant q.pool.length) (insidePR q) (constant 0)

def lookupClosurePR (n d : Nat) : E :=
  eqIf (left (left (right (right rootRow)))) (constant 4)
    (chooseZero (right (right (right rootRow)))
      (FiniteDispatch.select planEncode checkedPR (left envField) (roster n d)) (constant 0))
    (constant 0)

theorem insideEq (q : Plan) : insidePR q = Fold.closureInsideCode q := by
  rw [Fold.closureInsideCode_eq,insidePR,poolCheckEq]
  rfl
theorem checkedEq : checkedPR = Fold.closureCheckedCode := by
  funext q
  rw [checkedPR,Fold.closureCheckedCode_eq,insideEq]
  rfl
theorem lookupClosureEq (n d : Nat) : lookupClosurePR n d = Fold.closureLookupCode n d := by
  rw [lookupClosurePR,Fold.closureLookupCode_eq,checkedEq]
  rfl

theorem closureRead (n d : Nat) (r b plan len values cache prior : M)
    (hv : verify n d prior = O)
    (ok : at2 (Fold.closurePR n d)
      (pairN r (pairN b (frame 4 (pairN plan (pairN len values)) cache))) prior = O) :
    cache = Z ∧ ∃ q : Plan, plan = lit (planEncode q) ∧ q.valid n d = true ∧
      q.base = true ∧ lit q.depth = S r ∧ b = lit (formEncode q.goal) ∧
      len = lit q.pool.length ∧ captures n d r prior q.pool values := by
  let x := pairN r (pairN b (frame 4 (pairN plan (pairN len values)) cache))
  let s := Aperture.PRA.push (pairN x prior) (Fin.elim0 : Fin 0 → M)
  rw [Fold.closureCode_eq,←lookupClosureEq] at ok
  change at2 (eqIf (one (lookupClosurePR n d) (pair (.proj 0) (.proj 1)))
    (constant 1) (constant 1) .zero) x prior = O at ok
  unfold at2 at ok
  rw [eqvE,oneE,pairE,constE,Equations.zero,Equations.proj,Equations.proj] at ok
  change eqv (eval (lookupClosurePR n d) s) O O Z = O at ok
  have hit : eval (lookupClosurePR n d) s = O := by
    by_cases yes : eval (lookupClosurePR n d) s = O
    · exact yes
    · rw [eqvMiss _ _ yes] at ok
      exact False.elim (Equations.nz _ ok.symm)
  have lookup : eval (lookupClosurePR n d) s =
      cond cache (eval (FiniteDispatch.select planEncode checkedPR (left envField) (roster n d)) s) Z := by
    unfold lookupClosurePR
    rw [eqvE,constE]
    have tagEq : eval (left (left (right (right rootRow)))) s = lit 4 := by
      simp only [rootRow,s,x,frame,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
    rw [tagEq,eqvHit _ _ rfl,chooseE,constE]
    have cacheEq : eval (right (right (right rootRow))) s = cache := by
      simp only [rootRow,s,x,frame,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
    rw [cacheEq]
    rfl
  rw [lookup] at hit
  have hc : cache = Z := by
    by_cases yes : cache = Z
    · exact yes
    · rw [condNZ yes] at hit
      exact False.elim (Equations.nz _ hit.symm)
  rw [hc,condZ] at hit
  refine ⟨hc,?_⟩
  have planEq : eval (left envField) s = plan := by
    simp only [envField,rootRow,s,x,frame,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
  by_cases seen : ∃ q ∈ roster n d, plan = lit (planEncode q)
  · obtain ⟨q,hq,e⟩ := seen
    rw [ModelBuild.hit (fun h => planEncode_inj h) checkedPR (left envField) s (planEq.trans e) hq] at hit
    refine ⟨q,e,(mem_roster q).mp hq,?_⟩
    unfold checkedPR at hit
    rw [eqvE,constE,constE] at hit
    have lenEq : eval (left (right envField)) s = len := by
      simp only [envField,rootRow,s,x,frame,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
    rw [lenEq] at hit
    have hl : len = lit q.pool.length := by
      by_cases yes : len = lit q.pool.length
      · exact yes
      · rw [eqvMiss _ _ yes] at hit
        exact False.elim (Equations.nz _ hit.symm)
    rw [eqvHit _ _ hl] at hit
    unfold insidePR at hit
    have hb : q.base = true := by
      cases h : q.base
      · rw [ite_eq_right (by simp [h]),constE] at hit
        exact False.elim (Equations.nz _ hit.symm)
      · rfl
    rw [ite_eq_left hb,eqvE,constE,incE,constE] at hit
    have ageEq : eval (left rootRow) s = r := by
      simp only [rootRow,s,x,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair]
    rw [ageEq] at hit
    have hr : (lit q.depth : M) = S r := by
      by_cases yes : (lit q.depth : M) = S r
      · exact yes
      · rw [eqvMiss _ _ yes] at hit
        exact False.elim (Equations.nz _ hit.symm)
    rw [eqvHit _ _ hr,eqvE,constE,constE] at hit
    have bodyEq : eval (left (right rootRow)) s = b := by
      simp only [rootRow,s,x,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
    rw [bodyEq] at hit
    have hbody : b = lit (formEncode q.goal) := by
      by_cases yes : b = lit (formEncode q.goal)
      · exact yes
      · rw [eqvMiss _ _ (Ne.symm yes)] at hit
        exact False.elim (Equations.nz _ hit.symm)
    rw [eqvHit _ _ hbody.symm] at hit
    have priorEq : eval (right (.proj 0 : E)) s = prior := by
      simp only [s,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,sndPair]
    have valuesEq : eval (right (right envField)) s = values := by
      simp only [envField,rootRow,s,x,frame,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
    have cap := capturedRead n d (left rootRow) (right (.proj 0)) (right (right envField)) q.pool s
      (priorEq.symm ▸ hv) hit
    rw [ageEq,priorEq,valuesEq] at cap
    exact ⟨hb,hr,hbody,hl,cap⟩
  · have miss := ModelBuild.miss planEncode checkedPR (left envField) s
      (ts := roster n d) (fun q hq e => seen ⟨q,hq,planEq.symm.trans e⟩)
    rw [miss] at hit
    exact False.elim (Equations.nz _ hit.symm)

theorem closureTag (n d : Nat) (r x prior : M) (a : Form)
    (ok : at2 (Fold.closurePR n d) (row a r x) prior = O) :
    tag x = lit 4 := by
  let s := Aperture.PRA.push (pairN (row a r x) prior) (Fin.elim0 : Fin 0 → M)
  rw [Fold.closureCode_eq,←lookupClosureEq] at ok
  unfold at2 at ok
  rw [eqvE,oneE,pairE,constE,Equations.zero,Equations.proj,Equations.proj] at ok
  change eqv (eval (lookupClosurePR n d) s) O O Z = O at ok
  have hit : eval (lookupClosurePR n d) s = O := by
    by_cases yes : eval (lookupClosurePR n d) s = O
    · exact yes
    · rw [eqvMiss _ _ yes] at ok
      exact False.elim (Equations.nz _ ok.symm)
  unfold lookupClosurePR at hit
  rw [eqvE,constE,constE] at hit
  have tagEq : eval (left (left (right (right rootRow)))) s = tag x := by
    simp only [rootRow,s,row,tag,clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
  rw [tagEq] at hit
  by_cases good : tag x = lit 4
  · exact good
  · rw [eqvMiss _ _ good] at hit
    exact False.elim (Equations.nz _ hit.symm)

theorem closureShape (n d : Nat) (r x prior : M) (a : Form)
    (hv : verify n d prior = O)
    (ok : at2 (Fold.closurePR n d) (row a r x) prior = O) :
    ∃ (q : Plan) (values : M), x = frame 4
      (pairN (lit (planEncode q)) (pairN (lit q.pool.length) values)) Z ∧
      q.valid n d = true ∧ q.base = true ∧ lit q.depth = S r ∧ q.goal = a ∧
      captures n d r prior q.pool values := by
  have ht := closureTag n d r x prior a ok
  let plan := F (args x)
  let len := F (G (args x))
  let values := G (G (args x))
  let cache := G x
  have shape : x = frame 4 (pairN plan (pairN len values)) cache := by
    dsimp only [plan,len,values,cache]
    rw [decodePair,decodePair]
    unfold frame tag args at *
    rw [←ht,decodePair,decodePair]
  rw [shape] at ok
  change at2 (Fold.closurePR n d)
    (pairN r (pairN (lit (formEncode a)) (frame 4 (pairN plan (pairN len values)) cache))) prior = O at ok
  obtain ⟨hc,q,hp,hq,hb,hr,ha,hl,hcap⟩ :=
    closureRead n d r (lit (formEncode a)) plan len values cache prior hv ok
  exact ⟨q,values,by rw [shape,hp,hl,hc],hq,hb,hr,
    (formEncode_inj (Packed.litInjective _ _ ha)).symm,hcap⟩

#print axioms closureShape
#print axioms capturedRead
#print axioms closureRead
end Aperture.Graded.Port.Numerical.FoldModel
