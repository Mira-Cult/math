import OrdinalAnalysisAdaptersPAClockReflection436.SourceGeneralizationGrounding
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

/-- The actual packed numerical environment has a primitive-recursive
maximum over its word entries, independent of its encoding size. -/
def envMaxStep:PR 3:=
  let w:PR 3:=.proj 1
  chooseZero w .zero (normMaxPR (hd w) (lookupPrev (.proj 2) w (tl w)))
def envMaxPR:PR 1:=two (paramCoursePR envMaxStep) (.proj 0) .zero
def envMax (w:M):M:=at1 envMaxPR w
theorem envMaxCourse (w:M):envMax w=at2 (paramCoursePR envMaxStep) w Z:=by
  unfold envMax envMaxPR at1;rw [twoE,Equations.proj,Equations.zero];rfl
theorem envMaxZero:envMax (Z:M)=Z:=by
  rw [envMaxCourse,paramCourseExact]
  unfold at3 envMaxStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=Z
  rw [condZ,Equations.zero]
theorem envMaxCons (a r:M):envMax (consN a r)=normMax a (envMax r):=by
  rw [envMaxCourse,paramCourseExact]
  let w:=consN a r
  let v:=push (Z:M) (push w (push (at2 (paramTablePR envMaxStep) w Z) Fin.elim0))
  have v1:v 1=w:=rfl
  have v2:v 2=at2 (paramTablePR envMaxStep) w Z:=rfl
  change eval envMaxStep v=_
  unfold envMaxStep
  rw [chooseE,Equations.proj,v1,condNZ (show w≠Z from Equations.nz _)]
  have hv:eval (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) v=envMax r:=by
    rw [paramLookup _ _ _ _ envMaxStep Z]
    · rw [tailE,Equations.proj,v1,tailCons,envMaxCourse]
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [tailE,Equations.proj,v1,tailCons];exact consGrows _ _
  rw [normMaxExact,headE,Equations.proj,v1,headCons,hv]

theorem envTailHead (e:M):head e≤ₚenvMax e∧envMax (tail e)≤ₚenvMax e:=by
  rcases splitWord e with z|⟨a,r,eq⟩
  · rw [z,envMaxZero];unfold head tail;rw [predZ,fstZ,sndZ,envMaxZero];exact ⟨leR _,leR _⟩
  · rw [eq,headCons,tailCons,envMaxCons]
    exact (normMaxLe _ _ _).mp (leR _)

private theorem pairWeak' (x y x' y':M) (hx:x≤ₚx') (hy:y≤ₚy'):
    pairN x y≤ₚpairN x' y':=by
  unfold pairN
  exact leTrans (leAddRight (triMono (leTrans (leAddRight hx _) (leAddLeft _ hy))) _)
    (leAddLeft _ hy)
private theorem pairLeftStep' (x y:M):pairN x y<ₚpairN (S x) y:=by
  unfold pairN
  rw [addSucc,triS,addSucc]
  exact leSucc (leAddRight (leParts (tri (x⊕ₚy)) (x⊕ₚy)) y)

/-- Updating an arbitrary actual environment slot at a new queried
numeral cannot exceed the old maximum together with that numeral. -/
theorem envMaxUpdate (x v e:M):envMax (setDyn x v e)≤ₚnormMax v (envMax e):=by
  let Q(k:M):Prop:=envMax (setDyn (F k) v (G k))≤ₚat2 (normMaxPR (.proj 0) (.proj 1)) v (envMax (G k))
  have all:∀ k:M,Q k:=by
    refine strongQF Q (by unfold Q envMax LEq setDyn;pra_matrix) ?_
    intro k ih
    let a:=F k
    let b:=G k
    have reb:pairN a b=k:=decodePair _
    change envMax (setDyn a v b)≤ₚat2 (normMaxPR (.proj 0) (.proj 1)) v (envMax b)
    unfold at2
    rw [normMaxExact,Equations.proj,Equations.proj]
    rcases casesZS a with z|⟨j,e⟩
    · rw [z,setDynZero,envMaxCons]
      exact (normMaxLe _ _ _).mpr ⟨(normMaxLe _ _ _).mp (leR _) |>.1,
        leTrans (envTailHead b).2 ((normMaxLe _ _ _).mp (leR _)).2⟩
    · rw [e,setDynSucc,envMaxCons]
      have small:pairN j (tail b)<ₚk:=by
        rw [←reb,e]
        exact ltOfLELT (pairWeak' _ _ _ _ (leR j) (tailLe b)) (pairLeftStep' _ _)
      have prior:=ih _ small
      simp only [Q,fstPair,sndPair] at prior
      unfold at2 at prior
      rw [normMaxExact,Equations.proj,Equations.proj] at prior
      have vb:v≤ₚnormMax v (envMax b):=((normMaxLe _ _ _).mp (leR _)).1
      have bb:envMax b≤ₚnormMax v (envMax b):=((normMaxLe _ _ _).mp (leR _)).2
      exact (normMaxLe _ _ _).mpr ⟨leTrans (envTailHead b).1 bb,
        leTrans prior ((normMaxLe _ _ _).mpr ⟨vb,leTrans (envTailHead b).2 bb⟩)⟩
  have h:=all (pairN x e)
  simp only [Q,fstPair,sndPair] at h
  unfold at2 at h
  rw [normMaxExact,Equations.proj,Equations.proj] at h
  exact h

#print axioms envMaxUpdate
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
