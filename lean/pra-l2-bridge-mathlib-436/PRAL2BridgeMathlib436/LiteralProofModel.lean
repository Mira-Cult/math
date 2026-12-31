import PRAL2BridgeMathlib436.LiteralSyntaxValidityModel
import L2LogicMathlib436.LiteralProofChecker

/-! Arbitrary-model arithmetic readback for the actual proof verifier.
The numerical recurrences are stated for all elements of a PRA model,
not only standard natural numbers. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.Parametric
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def proofInfoM (h p : M) := consN h p
def proofRawM (e n : M) := at2 proofLiteral e n

theorem proofRawCourse (e n : M) : proofRawM e n=courseM proofStepPR e n := by
  unfold proofRawM proofLiteral at2
  rw [twoE,Equations.proj,Equations.proj];rfl
theorem proofRawUnfold (e n : M) : proofRawM e n=
    eval proofStepPR (environment3 e n (tableM proofStepPR e n)) := by
  rw [proofRawCourse,courseEq];rfl

theorem proofInfoNonzero (h p : M) : proofInfoM h p≠Z := by
  exact Equations.nz _
theorem proofInfoHead (h p : M) : head (proofInfoM h p)=h := headCons h p
theorem proofInfoTail (h p : M) : tail (proofInfoM h p)=p := tailCons h p

theorem proofInfoCanonical (v : M) (h : v≠Z) : v=proofInfoM (head v) (tail v) := by
  rcases splitWord v with z|⟨a,b,e⟩
  · exact False.elim (h z)
  · rw [e,headCons,tailCons];rfl

theorem listArgM {n : Nat} (i : Nat) (a : PR n) (xs : Fin n→M) :
    eval (listArgPR i a) xs=slot (lit i) (eval a xs) := by
  induction i generalizing a with
  | zero=>rw [listArgPR,headE];change head (eval a xs)=head (drop Z (eval a xs)); rw [dropZ]
  | succ i ih=>
    rw [listArgPR,ih,tailE]
    change head (drop (lit i) (tail (eval a xs)))=head (drop (S (lit i)) (eval a xs))
    rcases splitWord (eval a xs) with z|⟨x,w,e⟩
    · rw [z,dropNil,tail,predZ,sndZ,dropNil]
    · rw [e,tailCons,dropCons]

theorem arityModel {n : Nat} (i : Nat) (a : PR n) (xs : Fin n→M) :
    eval (arityPR i a) xs=if width (eval a xs)=lit i then S Z else Z := by
  induction i generalizing a with
  | zero =>
    rw [arityPR,chooseE,constE,Equations.zero]
    change cond (eval a xs) (S Z) Z=(if width (eval a xs)=Z then S Z else Z)
    by_cases h:eval a xs=Z
    · rw [h,condZ,widthNil]; simp
    · rw [condNZ h]
      have hv : width (eval a xs)≠Z := by
        intro hz
        have ev:=widthEnd (eval a xs)
        rw [hz,dropZ] at ev
        exact h ev
      simp [hv]
  | succ i ih=>
    rw [arityPR,chooseE,Equations.zero,ih,tailE]
    by_cases h:eval a xs=Z
    · rw [h,condZ,widthNil]
      have hn : (Z:M)≠lit (i+1):=fun h=>Equations.nz (lit i) h.symm
      simp [hn]
    · rw [condNZ h]
      have ev:=proofInfoCanonical (eval a xs) h
      have hw : width (eval a xs)=S (width (tail (eval a xs))) := by
        conv_lhs => rw [ev]
        exact widthCons _ _
      rw [hw]
      have iff : S (width (tail (eval a xs)))=lit (i+1) ↔ width (tail (eval a xs))=lit i := by
        change S _=S _ ↔ _
        exact ⟨fun e=>by simpa only [predS] using congrArg P e,congrArg S⟩
      simp only [iff]

#print axioms proofRawUnfold
#print axioms listArgM
#print axioms arityModel

theorem condModel (a b c : M) : cond a b c=(if a=Z then b else c) := by
  by_cases h:a=Z
  · rw [h,condZ];simp
  · rw [condNZ h];simp [h]
theorem maxPRModel {n : Nat} (a b : PR n) (xs : Fin n→M) :
    eval (maxPR a b) xs=(if eval a xs<ₚeval b xs then eval b xs else eval a xs) := by
  unfold maxPR
  rcases leOrLt (eval b xs) (eval a xs) with h|h
  · rw [ltIfNo _ _ _ _ _ h]
    have no : ¬eval a xs<ₚeval b xs := fun t=>notLT _ (leTrans t h)
    simp [no]
  · rw [ltIfYes _ _ _ _ _ h];simp [h]

noncomputable def maxM (a b : M) := if a<ₚ b then b else a

theorem andPRModel {n : Nat} (a b : PR n) (xs : Fin n→M) :
    eval (andPR a b) xs=if eval a xs=Z then Z else eval b xs := by
  rw [andPR,chooseE,Equations.zero,condModel]
theorem nonzeroPRModel {n : Nat} (a : PR n) (xs : Fin n→M) :
    eval (nonzeroPR a) xs=if eval a xs=Z then Z else S Z := by
  rw [nonzeroPR,chooseE,Equations.zero,constE,condModel];rfl
theorem isEqPRModel {n : Nat} (a b : PR n) (xs : Fin n→M) :
    eval (isEqPR a b) xs=if eval a xs=eval b xs then S Z else Z := by
  rw [isEqPR,eqIfE',Equations.zero,constE];rfl
theorem guardPRModel {n : Nat} (g p : PR n) (xs : Fin n→M) :
    eval (guardPR g p) xs=if eval g xs=Z then Z else eval p xs := by
  rw [guardPR,chooseE,Equations.zero,condModel]
theorem infoPRModel {n : Nat} (h p : PR n) (xs : Fin n→M) :
    eval (somePR h p) xs=proofInfoM (eval h xs) (eval p xs) := by
  rw [somePR,incE,pairE];rfl
theorem tagPairModel {n : Nat} (t : Nat) (a b : PR n) (xs : Fin n→M) :
    eval (tagPair t a b) xs=codeTwoM t (eval a xs) (eval b xs) := by
  rw [tagPair,pairE,pairE,constE];rfl
theorem formHeightPRModel {n : Nat} (p : PR n) (xs : Fin n→M) :
    eval (formHeightPR p) xs=formHeightM (eval p xs) := by rw [formHeightPR,oneE];rfl

theorem axResultModel {n : Nat} (a : PR n) (xs : Fin n→M) :
    eval (axResultPR a) xs=if eval a xs=Z then Z else proofInfoM (S (head (eval a xs))) (tail (eval a xs)) := by
  rw [axResultPR,chooseE,Equations.zero,condModel,infoPRModel,incE,headE,tailE]

theorem extraResultModel {n : Nat} (e p : PR n) (xs : Fin n→M) :
    eval (extraResultPR e p) xs=if eval e xs=eval p xs ∧ formHeightM (eval p xs)≠Z
      then proofInfoM (S (formHeightM (eval p xs))) (eval p xs) else Z := by
  rw [extraResultPR,guardPRModel,andPRModel,isEqPRModel,nonzeroPRModel,formHeightPRModel,infoPRModel,incE,formHeightPRModel]
  by_cases h:eval e xs=eval p xs <;> by_cases j:formHeightM (eval p xs)=Z <;> simp [h,j,Equations.nz]

theorem mpResultModel {n : Nat} (p q a b : PR n) (xs : Fin n→M) :
    eval (mpResultPR p q a b) xs=if eval a xs≠Z ∧ eval b xs≠Z ∧
      tail (eval a xs)=codeTwoM 3 (eval p xs) (eval q xs) ∧ tail (eval b xs)=eval p xs ∧
      formHeightM (eval p xs)≠Z ∧ formHeightM (eval q xs)≠Z
      then proofInfoM (S (maxM (maxM (formHeightM (eval p xs)) (formHeightM (eval q xs)))
        (maxM (head (eval a xs)) (head (eval b xs))))) (eval q xs)
      else Z := by
  simp only [mpResultPR,guardPRModel,andPRModel,isEqPRModel,nonzeroPRModel,formHeightPRModel,infoPRModel,
    incE,maxPRModel,tagPairModel,headE,tailE,maxM]
  by_cases h:eval a xs=Z <;> by_cases j:eval b xs=Z <;>
    by_cases k:tail (eval a xs)=codeTwoM 3 (eval p xs) (eval q xs) <;>
    by_cases l:tail (eval b xs)=eval p xs <;> by_cases v:formHeightM (eval p xs)=Z <;>
    by_cases w:formHeightM (eval q xs)=Z <;> simp [h,j,k,l,v,w,Equations.nz]
  rfl

theorem genResultModel {n : Nat} (t x p a : PR n) (xs : Fin n→M) :
    eval (genResultPR t x p a) xs=if eval a xs≠Z ∧ tail (eval a xs)=eval p xs ∧ formHeightM (eval p xs)≠Z
      then proofInfoM (S (maxM (formHeightM (eval p xs)) (head (eval a xs)))) (pairN (eval t xs) (pairN (eval x xs) (eval p xs))) else Z := by
  simp only [genResultPR,guardPRModel,andPRModel,isEqPRModel,nonzeroPRModel,formHeightPRModel,infoPRModel,
    incE,maxPRModel,headE,tailE,maxM,pairE]
  by_cases h:eval a xs=Z <;> by_cases j:tail (eval a xs)=eval p xs <;>
    by_cases v:formHeightM (eval p xs)=Z <;> simp [h,j,v,Equations.nz]

#print axioms mpResultModel
#print axioms genResultModel


theorem slotLe (i : Nat) (w : M) : slot (lit i) w≤ₚw := by
  induction i generalizing w with
  | zero=>
    rcases splitWord w with z|⟨x,t,e⟩
    · rw [z,slotNil];exact leR _
    · change slot Z w≤ₚw
      rw [e,slotZ]
      exact leTrans (leStep _) (consHeadGrows _ _)
  | succ i ih=>
    rcases splitWord w with z|⟨x,t,e⟩
    · rw [z,slotNil];exact leR _
    · rw [e]
      change slot (S (lit i)) (consN x t)≤ₚ_
      rw [slotS]
      exact leTrans (ih t) (leTrans (leStep _) (consGrows _ _))

theorem proofArgModel (i : Nat) (e n c : M) :
    eval (proofArg i) (environment3 e n c)=slot (lit i) (G n) := by
  rw [proofArg,listArgM,bodyValue]

theorem proofBackModel (i : Nat) (e n : M) (h:F n≠Z) :
    eval (back (proofArg i)) (environment3 e n (tableM proofStepPR e n))=
      proofRawM e (slot (lit i) (G n)) := by
  rw [backValue proofStepPR e n (proofArg i) (by
    rw [proofArgModel]
    have b : G n<ₚn:=by rw [←decodePair n]; rw [sndPair]; exact pairRightStrict _ _ h
    exact leTrans (leSucc (slotLe i (G n))) b),proofArgModel,proofRawCourse]

theorem proofRawAx (e n : M) (ht:F n=lit 0) :
    proofRawM e n=
      if at1 axLiteral (G n)=Z then Z else proofInfoM (S (head (at1 axLiteral (G n)))) (tail (at1 axLiteral (G n))) := by
  rw [proofRawUnfold,proofStepPR,isTagValue,ht]
  simp only [ite_true,axResultModel,oneE,bodyValue]

theorem proofRawExtra (e n : M) (ht:F n=lit 1) :
    proofRawM e n=if e=G n ∧ formHeightM (G n)≠Z then proofInfoM (S (formHeightM (G n))) (G n) else Z := by
  have h0 : (lit 1:M)≠lit 0:=fun e=>by have :=litInjective 1 0 e;omega
  rw [proofRawUnfold,proofStepPR,isTagValue,ht]
  simp only [h0,ite_false,isTagValue,ht,ite_true,extraResultModel,bodyValue,Equations.proj]
  rfl

theorem proofRawMP (e n : M) (ht:F n=lit 2) :
    let p:=slot (lit 0) (G n)
    let q:=slot (lit 1) (G n)
    let a:=proofRawM e (slot (lit 2) (G n))
    let b:=proofRawM e (slot (lit 3) (G n))
    proofRawM e n=if width (G n)=lit 4 ∧ a≠Z ∧ b≠Z ∧ tail a=codeTwoM 3 p q ∧ tail b=p ∧
      formHeightM p≠Z ∧ formHeightM q≠Z then
      proofInfoM (S (maxM (maxM (formHeightM p) (formHeightM q)) (maxM (head a) (head b)))) q else Z := by
  have h0 : (lit 2:M)≠Z:=fun e=>by have :=litInjective 2 0 e;omega
  have h1 : (lit 2:M)≠lit 1:=fun e=>by have :=litInjective 2 1 e;omega
  have hn:F n≠Z:=ht.trans_ne h0
  dsimp only
  conv_lhs => rw [proofRawUnfold]
  let C:=environment3 e n (tableM proofStepPR e n)
  change eval proofStepPR C=_
  rw [proofStepPR]
  have h00 : (lit 2:M)≠lit 0:=h0
  simp only [C] at *
  simp only [h00,ite_false,isTagValue,ht,h1,ite_true,guardPRModel,arityModel,bodyValue,mpResultModel,
    proofArgModel,proofBackModel _ _ _ hn]
  by_cases h:width (G n)=lit 4 <;> simp [h,Equations.nz]

theorem proofRawGen (e n : M) (t : Nat) (h : t=3∨t=4) (ht:F n=lit t) :
    let x:=slot (lit 0) (G n)
    let p:=slot (lit 1) (G n)
    let a:=proofRawM e (slot (lit 2) (G n))
    proofRawM e n=if width (G n)=lit 3 ∧ a≠Z ∧ tail a=p ∧ formHeightM p≠Z then
      proofInfoM (S (maxM (formHeightM p) (head a))) (codeTwoM (t+2) x p) else Z := by
  have h0 : (lit t:M)≠Z:=fun e=>by have :=litInjective t 0 e;omega
  have hn : F n≠Z:=ht.trans_ne h0
  rcases h with rfl|rfl
  · have h1 : (lit 3:M)≠lit 1:=fun e=>by have :=litInjective 3 1 e;omega
    have h2 : (lit 3:M)≠lit 2:=fun e=>by have :=litInjective 3 2 e;omega
    dsimp only
    conv_lhs => rw [proofRawUnfold]
    let C:=environment3 e n (tableM proofStepPR e n)
    change eval proofStepPR C=_
    rw [proofStepPR]
    simp only [C] at *
    have h00 : (lit 3:M)≠lit 0:=h0
    simp only [h00,h1,h2,ite_false,isTagValue,ht,ite_true,guardPRModel,arityModel,bodyValue,genResultModel,
      proofArgModel,proofBackModel _ _ _ hn,constE,codeTwoM]
    by_cases h:width (G n)=lit 3 <;> simp [h,Equations.nz]
  · have h1 : (lit 4:M)≠lit 1:=fun e=>by have :=litInjective 4 1 e;omega
    have h2 : (lit 4:M)≠lit 2:=fun e=>by have :=litInjective 4 2 e;omega
    have h3 : (lit 4:M)≠lit 3:=fun e=>by have :=litInjective 4 3 e;omega
    dsimp only
    conv_lhs => rw [proofRawUnfold]
    let C:=environment3 e n (tableM proofStepPR e n)
    change eval proofStepPR C=_
    rw [proofStepPR]
    simp only [C] at *
    have h00 : (lit 4:M)≠lit 0:=h0
    simp only [h00,h1,h2,h3,ite_false,isTagValue,ht,ite_true,guardPRModel,arityModel,bodyValue,genResultModel,
      proofArgModel,proofBackModel _ _ _ hn,constE,codeTwoM]
    by_cases h:width (G n)=lit 3 <;> simp [h,Equations.nz]

theorem proofRawBad (e n : M) (h:∀ t<5,F n≠lit t) : proofRawM e n=Z := by
  rw [proofRawUnfold,proofStepPR,isTagValue]
  simp only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
    ite_false,isTagValue,Equations.zero]

#print axioms proofRawMP
#print axioms proofRawGen
#print axioms proofRawBad


theorem chooseRowsValue (r : PR 1) (rs : List (PR 1)) (i a : M) :
    at2 (chooseRows (r::rs)) i a=(if i=Z then at1 r a else at2 (chooseRows rs) (P i) a) := by
  unfold at2
  rw [chooseRows,chooseE,Equations.proj,condModel,oneE,twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem chooseRowsModel (rows : List (PR 1)) (i a : M) :
    at2 (chooseRows rows) i a≠Z →
      ∃ j : Fin rows.length, i=lit j.val ∧ at2 (chooseRows rows) i a=at1 rows[j] a := by
  induction rows generalizing i with
  | nil=>simp [chooseRows,at2,Equations.zero]
  | cons r rs ih=>
    rw [chooseRowsValue]
    by_cases h:i=Z
    · rw [h];simp only [ite_true]
      intro _
      exact ⟨0,rfl,rfl⟩
    · simp only [h,ite_false]
      intro hn
      obtain ⟨j,ej,ev⟩:=ih (P i) hn
      let j' : Fin (r::rs).length:=⟨j.val+1,by simp⟩
      refine ⟨j',?_,?_⟩
      · change i=S (lit j.val)
        rw [←ej,pos h]
      · exact ev

theorem axLiteralModelValue (n : M) :
    at1 axLiteral n=at2 (chooseRows literalRows) (F n) (G n) := by
  unfold at1 axLiteral at2
  rw [twoE,oneE,oneE]
  simp only [Equations.proj]
  rfl

theorem axLiteralModel (n : M) (h:at1 axLiteral n≠Z) :
    ∃ j : Fin literalRows.length, F n=lit j.val ∧ at1 axLiteral n=at1 literalRows[j] (G n) := by
  rw [axLiteralModelValue] at h ⊢
  exact chooseRowsModel literalRows (F n) (G n) h

theorem checkRawModel (e n target : M) :
    eval checkRawLiteral (environment3 e n target)=
      if proofRawM e (G n)≠Z ∧ head (proofRawM e (G n))=F n ∧ tail (proofRawM e (G n))=target
      then S Z else Z := by
  have h : eval proofInfoPR (environment3 e n target)=proofRawM e (G n) := by
    unfold proofInfoPR proofRawM at2
    rw [twoE,oneE,Equations.proj,Equations.proj];rfl
  simp only [checkRawLiteral,andPRModel,nonzeroPRModel,isEqPRModel,headE,tailE,h,oneE,Equations.proj]
  change (if (if proofRawM e (G n)=Z then Z else S Z)=Z then Z else
    if (if head (proofRawM e (G n))=F n then S Z else Z)=Z then Z else
      if tail (proofRawM e (G n))=target then S Z else Z)=_
  by_cases v:proofRawM e (G n)=Z <;> by_cases a:head (proofRawM e (G n))=F n <;>
    by_cases b:tail (proofRawM e (G n))=target <;> simp [v,a,b,Equations.nz]

#print axioms axLiteralModel
#print axioms checkRawModel


theorem rowHeights (hs : List (PR 1)) (a : M) :
    at1 (hs.foldr (fun h r=>andPR (nonzeroPR h) r) (constant 1)) a≠Z ↔ ∀ h∈hs,at1 h a≠Z := by
  induction hs with
  | nil=>simp [at1,constE]; exact Equations.nz Z
  | cons h hs ih=>
    simp only [List.foldr_cons,List.mem_cons]
    change eval (andPR (nonzeroPR h) (hs.foldr (fun h r=>andPR (nonzeroPR h) r) (constant 1))) (push a Fin.elim0)≠Z ↔ _
    rw [andPRModel,nonzeroPRModel]
    change (if (if at1 h a=Z then Z else S Z)=Z then Z else at1 (hs.foldr (fun h r=>andPR (nonzeroPR h) r) (constant 1)) a)≠Z ↔ _
    by_cases e:at1 h a=Z
    · simp [e]
    · simp [e,Equations.nz,ih]

theorem rowGuardModel (k : Nat) (hs : List (PR 1)) (guard result : PR 1) (a : M)
    (ok:at1 (rowPR k hs guard result) a≠Z) :
    width a=lit k ∧ (∀ h∈hs,at1 h a≠Z) ∧ at1 guard a≠Z ∧
      tail (at1 (rowPR k hs guard result) a)=at1 result a := by
  let H:=hs.foldr (fun h r=>andPR (nonzeroPR h) r) (constant 1)
  have eq : at1 (rowPR k hs guard result) a=
      if width a=lit k ∧ at1 H a≠Z ∧ at1 guard a≠Z then
        proofInfoM (at1 (hs.foldr maxPR (constant 1)) a) (at1 result a) else Z := by
    unfold at1
    simp only [rowPR,chooseE,andPRModel,arityModel,Equations.proj,Equations.zero,condModel,infoPRModel,H]
    change (if (if (if width a=lit k then S Z else Z)=Z then Z else
        if at1 H a=Z then Z else at1 guard a)=Z then Z else
          proofInfoM (at1 (hs.foldr maxPR (constant 1)) a) (at1 result a))=
      (if width a=lit k ∧ at1 H a≠Z ∧ at1 guard a≠Z then
        proofInfoM (at1 (hs.foldr maxPR (constant 1)) a) (at1 result a) else Z)
    by_cases w:width a=lit k <;> by_cases h:at1 H a=Z <;> by_cases g:at1 guard a=Z <;> simp [w,h,g,Equations.nz]
  by_cases h:width a=lit k ∧ at1 H a≠Z ∧ at1 guard a≠Z
  · refine ⟨h.1,(rowHeights hs a).mp h.2.1,h.2.2,?_⟩
    rw [eq]
    split
    · exact proofInfoTail _ _
    · rename_i hn;exact False.elim (hn h)
  · rw [eq] at ok
    exact False.elim (ok (by simp [h]))

#print axioms rowGuardModel

end L2Logic.CodedOmega.Literal.ModelArithmetic
