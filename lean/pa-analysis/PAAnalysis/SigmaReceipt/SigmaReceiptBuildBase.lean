import PAAnalysis.SigmaReceipt.SigmaReceiptSemanticBase
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness

@[simp] theorem modeN_node (k m f e p : Nat) : modeN (node k m f e p)=m := by simp [modeN,node,decoded]
@[simp] theorem formN_node (k m f e p : Nat) : formN (node k m f e p)=f := by simp [formN,node,decoded]
@[simp] theorem envN_node (k m f e p : Nat) : envN (node k m f e p)=e := by simp [envN,node,decoded]

def Has (b : Body) (w : Word) (m : Nat) : Prop := ∃ r : Nat,
    unary checkPR r=1 ∧ modeN r=m ∧ formN r=formCode b.form ∧ envN r=pack w

theorem eitherMem (P : Nat→Prop) (owner : E) (r : Nat) (g : G) (gs : List G)
    (h : g∈gs) (ok : g.holds P owner r) : (either gs).holds P owner r := by
  induction gs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|e
    · exact .inl (e ▸ ok)
    · exact .inr (ih e)

theorem admit (r : Nat) (g : G) (h : modeN r<2)
    (hg : g∈[atomic 0 false false,atomic 1 true false,atomic 2 false true,atomic 3 true true,
      binary 4 false,binary 5 true,existential,universal])
    (ok : g.holds (fun j=>unary checkPR j=1) I r) : unary checkPR r=1 := by
  apply (checkLocal r).mpr
  change _ ∧ _
  exact ⟨by simpa only [holds,modeEval,runI,runC] using h,eitherMem _ _ _ _ _ hg ok⟩

theorem payloadStrict (k m f e p : Nat) (hk : 0<k) : p<node k m f e p := by
  have h1 := encode_leRight e p
  have h2 := encode_leRight f (encode e p)
  have h3 := encode_leRight m (encode f (encode e p))
  have h4 := encode_leRight 0 (encode m (encode f (encode e p)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))) (encode_lt_left hk (Nat.le_refl _))

theorem packMemberLt (w : Word) (a : Nat) (h : a∈w) : a<pack w := by
  induction w with
  | nil=>contradiction
  | cons b w ih=>
    change a<encode b (pack w)+1
    rcases List.mem_cons.mp h with e|e
    · subst a; exact Nat.lt_succ_of_le (encode_leLeft b (pack w))
    · exact Nat.lt_trans (ih e) (Nat.lt_succ_of_le (encode_leRight b (pack w)))

private theorem posHeight (t : Term) : 0<termHeight t := by cases t <;> simp [termHeight]

def atomBody (l n : Bool) (t u : Term) : Body :=
  if l then if n then .negLt t u else .lt t u else if n then .negEq t u else .eq t u

def atomTag (l n : Bool) : Nat := if n then if l then 3 else 2 else if l then 1 else 0

theorem buildAtom (l n : Bool) (t u : Term) (w : Word) (m : Nat) (hm : m=0∨m=1)
    (h : m=1→(atomBody l n t u).form.holds (termEnv w)) : Has (atomBody l n t u) w m := by
  let b := atomBody l n t u
  let k := atomTag l n
  let r := node k m (formCode b.form) (pack w) (encode (termCode t) (termCode u))
  refine ⟨r,?_,modeN_node ..,formN_node ..,envN_node ..⟩
  have hm' : modeN r<2 := by rw [modeN_node];rcases hm with e|e <;> simp [e]
  apply admit r (atomic k l n) hm'
  · cases l <;> cases n <;> simp [k,atomTag]
  · have ht:=posHeight t
    have hu:=posHeight u
    cases l <;> cases n <;>
      simp only [atomic,both,holds,unlessSyntax,runC,runI,termOK,termHeightEval,valueEval,
        formEval,envEval,modeEval,atom,neg,runP,runIncE,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
        true_and,and_true,r,runTag,runPayload,runF,runT,decoded,modeN_node,formN_node,envN_node,k,b,atomTag,atomBody,
        Body.form,formCode,termHeightExact,termEvalExact] at *
    all_goals
      -- Keep the explicit record fields rather than evaluate the PR AST.
      refine ⟨ht,hu,?_⟩
      rcases hm with e|e
      · exact .inl e
      · right
        first | exact h e | exact Nat.lt_or_gt_of_ne (h e) | exact Nat.lt_succ_iff.mpr (Nat.not_lt.mp (h e))

#print axioms admit
#print axioms buildAtom
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
