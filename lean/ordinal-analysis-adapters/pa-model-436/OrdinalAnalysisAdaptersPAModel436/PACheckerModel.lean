import PALogic.NumericCheck.PACertificatePR
import PRALogic.ModelAutomation.WordIndex

/-! The literal canonical PA proof checker in arbitrary PRA models:
constructor fields and valid-child lookups are exact at dynamic indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR termHeightPR safePR freePR formSubPR termSubPR
attribute [local instance] Classical.propDecidable

def vec (c w : M) := push c (push w Fin.elim0)
def word : List M→M
  | [] => Z
  | a::l => consN a (word l)

@[pra_eval] theorem wordLength (w : List M) : at1 wordLengthPR (word w)=lit w.length := by
  induction w with
  | nil => exact lengthZero
  | cons a w ih => rw [word,lengthCons,ih];rfl

@[pra_eval] theorem wordGet (i : Nat) (w : List M) :
    at2 wordGetDPR (lit i) (word w)=(w[i]?).getD Z := by
  induction i generalizing w with
  | zero => cases w with
    | nil => rw [wordGetE];change head (run tails Z Z)=Z;rw [runZ,head,predZ,fstZ]
    | cons a w => exact getZero a (word w)
  | succ i ih =>
    cases w with
    | nil =>
      rw [wordGetE]
      have hz : at1 tails (Z : M)=Z := by unfold tails at1;rw [tailE,Equations.proj];change tail Z=Z;rw [tail,predZ,sndZ]
      rw [word,runStable hz,head,predZ,fstZ]
      rfl
    | cons a w => change at2 wordGetDPR (S (lit i)) (consN a (word w))=_;rw [getSucc,ih];rfl

@[pra_eval] theorem fldModel (i tag : Nat) (w : List M) (s : M) :
    Aperture.PRA.eval (fld i) (vec (pairN (lit tag) (word w)) s)=(w[i]?).getD Z := by
  rw [fld,twoE,constE,payload,oneE,Equations.proj,gE]
  change at2 wordGetDPR (lit i) (G (pairN (lit tag) (word w)))=_
  rw [sndPair,wordGet]

@[pra_eval] theorem htModel {k : Nat} (a : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (ht a) v=F (Aperture.PRA.eval a v) := by rw [ht,oneE,fE]
@[pra_eval] theorem rawModel {k : Nat} (a : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (raw a) v=G (Aperture.PRA.eval a v) := by rw [raw,oneE,gE]
@[pra_eval] theorem taggedModel {k : Nat} (t : Nat) (a : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (tagged t a) v=pairN (lit t) (Aperture.PRA.eval a v) := by rw [tagged,pairE,constE]
@[pra_eval] theorem binModel {k : Nat} (t : Nat) (a b : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (bin t a b) v=pairN (lit t) (pairN (Aperture.PRA.eval a v) (Aperture.PRA.eval b v)) := by rw [bin,taggedModel,pairE]

private theorem selectModel (ts : List Nat) (tag : Nat) (p s : M) (h : tag ∈ ts) :
    Aperture.PRA.eval (select ts) (vec (pairN (lit tag) p) s)=Aperture.PRA.eval (rule tag) (vec (pairN (lit tag) p) s) := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    unfold select
    rw [eqIfE',oneE,Equations.proj,fE,constE]
    change (if F (pairN (lit tag) p)=lit t then _ else _)=_
    rw [fstPair]
    by_cases e : tag=t
    · subst t;rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun he => e (litInjective _ _ he))]
      exact ih ((List.mem_cons.mp h).resolve_left e)

/-- Exact generated row for every one of the nineteen original PA tags,
with hundreds of nonstandard codes allowed in its fields. -/
theorem rowRuleModel (tag : Nat) (h : tag<19) (w : List M) :
    at1 rows (pairN (lit tag) (word w)) =
      Aperture.PRA.eval (rule tag) (vec (pairN (lit tag) (word w)) (at1 (tablePR step) (pairN (lit tag) (word w)))) := by
  rw [rows,courseExact]
  unfold at2 step
  exact selectModel _ _ _ _ (List.mem_range.mpr h)

private theorem allBitsModel {k : Nat} (g : List (PR k)) (v : Fin k→M)
    (h : ∀ a∈g,Aperture.PRA.eval a v≠Z) : Aperture.PRA.eval (allBits g) v=S Z := by
  induction g with
  | nil => exact constE 1 _
  | cons a g ih =>
    rw [allBits,chooseE,condNZ (h a (by simp))]
    exact ih (fun b hb => h b (by simp [hb]))

theorem checkedModel (tag : Nat) (w : List M) (s : M) (g : List (PR 2)) (h p : PR 2)
    (hg : ∀ a∈g, Aperture.PRA.eval a (vec (pairN (lit tag) (word w)) s)≠Z) :
    Aperture.PRA.eval (checked w.length g h p) (vec (pairN (lit tag) (word w)) s)=
      pairN (Aperture.PRA.eval h (vec (pairN (lit tag) (word w)) s)) (Aperture.PRA.eval p (vec (pairN (lit tag) (word w)) s)) := by
  unfold checked
  rw [chooseE,pairE,allBitsModel]
  · rw [condNZ (Equations.nz _)]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [eqBit,eqIfE',constE,oneE,payload,oneE,Equations.proj,gE,constE,Equations.zero]
      change (if at1 wordLengthPR (G (pairN (lit tag) (word w)))=lit w.length then (lit 1 : M) else Z)≠Z
      rw [sndPair,wordLength,ite_eq_left rfl]
      exact Equations.nz _
    · exact hg a ha

theorem wordMemberLt (a : M) (w : List M) (ha : a∈w) : a<ₚ word w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact consHeadGrows a _
    · exact leTrans (ih ha) (leTrans (leStep _) (consGrows b (word w)))

def parentCode (tag : Nat) (w : List M) := pairN (lit tag) (word w)
def rowVec (tag : Nat) (w : List M) := vec (parentCode tag w) (at1 (tablePR step) (parentCode tag w))

@[pra_eval] theorem priorFieldModel (tag i : Nat) (w : List M) (hi : i<w.length) :
    Aperture.PRA.eval (lookupPrev (.proj 1) (.proj 0) (fld i)) (rowVec tag w) = at1 rows ((w[i]?).getD Z) := by
  have hm : (w[i]?).getD Z ∈ w := by rw [List.getElem?_eq_getElem hi];exact List.getElem_mem _
  rw [lookupValue (.proj 1) (.proj 0) (fld i) (rowVec tag w) step]
  · rw [rowVec,parentCode,fldModel,rows]
  · rw [Equations.proj,Equations.proj];rfl
  · rw [rowVec,parentCode,fldModel,Equations.proj]
    change (w[i]?).getD Z <ₚ pairN (lit tag) (word w)
    exact leTrans (wordMemberLt _ _ hm) (sndSmall _ _)

/-- Verify the literal checker on a canonical wrapper of an already paid
row, with no standardness assumption on any of the numbers. -/
theorem acceptRow (p h f : M) (hn : h≠Z) (hr : at1 rows p=pairN h (G f))
    (hf : at1 formValidPR f=S Z) : at2 checkedPR (pairN h p) f=S Z := by
  let v := vec (pairN h p) f
  change Aperture.PRA.eval checkedPR v=S Z
  unfold checkedPR
  apply allBitsModel
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · rw [htModel,oneE,rawModel,Equations.proj]
    change F (at1 rows (G (pairN h p))) ≠ Z
    rw [sndPair,hr,fstPair];exact hn
  · rw [eqBit,eqIfE',htModel,oneE,rawModel,htModel,Equations.proj,constE,Equations.zero]
    change (if F (at1 rows (G (pairN h p)))=F (pairN h p) then (lit 1:M) else Z)≠Z
    rw [sndPair,hr,fstPair,fstPair,ite_eq_left rfl];exact Equations.nz _
  · rw [formOK,oneE,Equations.proj]
    change at1 formValidPR f≠Z
    rw [hf];exact Equations.nz _
  · rw [eqBit,eqIfE',rawModel,oneE,rawModel,rawModel,Equations.proj,constE,Equations.zero]
    rw [Equations.proj]
    change (if G (at1 rows (G (pairN h p)))=G f then (lit 1:M) else Z)≠Z
    rw [sndPair,hr,sndPair,ite_eq_left rfl];exact Equations.nz _

#print axioms priorFieldModel
#print axioms acceptRow
#print axioms rowRuleModel
#print axioms checkedModel
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
