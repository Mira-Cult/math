import OrdinalAnalysisAdaptersPAClockReflection436.StackHardyStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def normMaxPR {k:Nat}(a b:PR k):PR k:=ltIf a b b a
noncomputable def normMax (a b:M):M:=if a<ₚb then b else a
theorem normMaxExact {k:Nat}(a b:PR k)(v:Fin k→M):
    eval (normMaxPR a b) v=normMax (eval a v) (eval b v) := by
  unfold normMaxPR normMax
  rcases leOrLt (eval b v) (eval a v) with h|h
  · rw [ltIfNo _ _ _ _ _ h]
    have hn:¬eval a v<ₚeval b v:=fun e=>notLT _ (leTrans e h)
    rw [ite_eq_right hn]
  · rw [ltIfYes _ _ _ _ _ h,ite_eq_left h]
theorem normMaxLe (a b n:M):normMax a b≤ₚn ↔ a≤ₚn ∧ b≤ₚn := by
  unfold normMax
  rcases leOrLt b a with h|h
  · have hn:¬a<ₚb:=fun e=>notLT _ (leTrans e h)
    rw [ite_eq_right hn]
    exact ⟨fun e=>⟨e,leTrans h e⟩,fun e=>e.1⟩
  · rw [ite_eq_left h]
    exact ⟨fun e=>⟨leTrans (leTrans (leStep _) h) e,e⟩,fun e=>e.2⟩

-- Store length of first equal-exponent run and maximal hereditary
-- coefficient together. This avoids a non-structural drop-run recursion.
def normNodePR {k:Nat}(e r l t:PR k):PR k:=
  let count:=chooseZero r (constant 1)
    (eqIf e (hd r) (inc (one first t)) (constant 1))
  pair count (normMaxPR count (normMaxPR (one second l) (one second t)))
def normStep : PR 3 :=
  let i:=PR.proj (1:Fin 3)
  let e:=hd i
  let r:=tl i
  chooseZero i .zero (normNodePR e r (lookupPrev (.proj 2) i e) (lookupPrev (.proj 2) i r))
def normDataPR : PR 1 := two (paramCoursePR normStep) (.proj 0) .zero
def normData (a:M):M:=at1 normDataPR a
def normM (a:M):M:=G (normData a)
def runCoeffM (a:M):M:=F (normData a)
theorem normDataCourse (a:M):normData a=at2 (paramCoursePR normStep) a Z := by
  unfold normData normDataPR at1
  rw [twoE,Equations.proj,Equations.zero];rfl
theorem normDataZero :normData (Z:M)=Z := by
  rw [normDataCourse,paramCourseExact]
  unfold at3 normStep
  rw [chooseE,Equations.proj];change cond Z _ _=Z
  rw [condZ,Equations.zero]
noncomputable def coeffCons (e r:M):M:=if r=Z then O else if e=head r then S (runCoeffM r) else O
theorem normNodeExact {k:Nat}(e r l t:PR k)(v:Fin k→M):
    eval (normNodePR e r l t) v=
      let c:=if eval r v=Z then O else if eval e v=head (eval r v) then S (F (eval t v)) else O
      pairN c (normMax c (normMax (G (eval l v)) (G (eval t v)))) := by
  unfold normNodePR
  simp only [pairE,normMaxExact,oneE,fE,gE,chooseE,eqIfE',constE,incE,headE]
  by_cases h:eval r v=Z
  · rw [h,condZ];simp [show (lit 1:M)=O from rfl]
  · rw [condNZ h,ite_eq_right h,show (lit 1:M)=O from rfl]
theorem normDataCons (e r:M):normData (consN e r)=
    pairN (coeffCons e r) (normMax (coeffCons e r) (normMax (normM e) (normM r))) := by
  rw [normDataCourse,paramCourseExact]
  let i:=consN e r
  let v:=push (Z:M) (push i (push (at2 (paramTablePR normStep) i Z) Fin.elim0))
  have v1:v 1=i:=rfl
  have v2:v 2=at2 (paramTablePR normStep) i Z:=rfl
  change eval normStep v=_
  unfold normStep
  rw [chooseE,Equations.proj,v1,condNZ (show i≠Z from Equations.nz _),normNodeExact]
  have he:eval (hd (.proj (1:Fin 3))) v=e:=by rw [headE,Equations.proj,v1,headCons]
  have hr:eval (tl (.proj (1:Fin 3))) v=r:=by rw [tailE,Equations.proj,v1,tailCons]
  have hl:eval (lookupPrev (.proj 2) (.proj 1) (hd (.proj 1))) v=normData e:=by
    rw [paramLookup _ _ _ _ normStep Z]
    · rw [he,normDataCourse]
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [he,Equations.proj,v1];exact leSucc (fstSmall _ _)
  have ht:eval (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) v=normData r:=by
    rw [paramLookup _ _ _ _ normStep Z]
    · rw [hr,normDataCourse]
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [hr,Equations.proj,v1];exact consGrows _ _
  rw [he,hr,hl,ht]
  rfl
theorem normZero :normM (Z:M)=Z := by rw [normM,normDataZero];exact sndZ
theorem coeffZero :runCoeffM (Z:M)=Z := by rw [runCoeffM,normDataZero];exact fstZ
theorem normCons (e r:M):normM (consN e r)=normMax (coeffCons e r) (normMax (normM e) (normM r)) := by
  change G (normData (consN e r))=_
  rw [normDataCons,sndPair]
theorem runCoeffCons (e r:M):runCoeffM (consN e r)=coeffCons e r := by
  change F (normData (consN e r))=_
  rw [normDataCons,fstPair]
theorem normConsLe (e r n:M):
    normM (consN e r)≤ₚn ↔ coeffCons e r≤ₚn ∧ normM e≤ₚn ∧ normM r≤ₚn := by
  rw [normCons,normMaxLe,normMaxLe]
#print axioms normDataCons
#print axioms normConsLe
end Aperture.PRA.LiteralDiagonal.Model
