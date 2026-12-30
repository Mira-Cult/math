import FiniteOrderCollapsing.PRA.LazyPRAModelWords
import FiniteOrderCollapsing.Numeric.LazyInvariantNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PRALogic.ModelAutomation
variable {M : Type} [Ops M] [Model M] {k : Nat}
attribute [local instance] Classical.propDecidable

def nodeM (tag : Nat) (fields : List M) : M := (modelCodec : RecordCodec M).node (lit tag) fields
def fieldM (i : Nat) (x : M) := (modelCodec : RecordCodec M).field x i

theorem mkPRE (t : Nat) (l : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (mkPR t l) xs = nodeM t (l.map (fun f => Aperture.PRA.eval f xs)) := by
  rw [mkPR,packE,List.map_cons,numPRE]
  rfl
theorem consPRE (a b : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (consPR a b) xs = consN (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) := by
  rw [consPR,incE,pairE];rfl

theorem fieldNodeM (t : Nat) (fs : List M) (i : Fin (fs.length+1)) :
    fieldM i.val (nodeM t fs) = ((lit t : M)::fs).get ⟨i.val,by simp⟩ :=
  (modelCodec : RecordCodec M).nodeField _ _ ⟨i.val,by simp⟩

theorem fieldE' (i : Nat) (p : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (field i p) xs=fieldM i (Aperture.PRA.eval p xs) := fieldE i p xs

theorem packMemberLt (fs : List M) (x : M) (h : x∈fs) :
    x<ₚ (modelCodec : RecordCodec M).pack fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    simp only [List.mem_cons] at h
    change x<ₚ consN a ((modelCodec : RecordCodec M).pack fs)
    rcases h with rfl|h
    · exact consHeadGrows _ _
    · exact leTrans (ih h) (leTrans (leStep _) (consGrows _ _))

theorem nodeFieldLt (t : Nat) (fs : List M) (x : M) (h : x∈fs) :
    x<ₚ nodeM t fs := packMemberLt _ _ (List.mem_cons_of_mem _ h)

theorem threeE (f : PR 3) (a b c : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (three f a b c) xs = at3 f (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) (Aperture.PRA.eval c xs) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i

theorem guardAllE (checks : List (PR k)) (out : PR k) (xs : Fin k → M)
    (h : ∀ p ∈ checks, Aperture.PRA.eval p xs≠Z) :
    Aperture.PRA.eval (guardAll checks out) xs=Aperture.PRA.eval out xs := by
  induction checks with
  | nil => rfl
  | cons a p ih =>
    unfold guardAll
    rw [List.foldr_cons,chooseE,condNZ (h a (by simp))]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem dispatchE (tag : PR k) (i j : Nat) (bs : List (PR k)) (xs : Fin k → M)
    (h : Aperture.PRA.eval tag xs=lit (i+j)) :
    Aperture.PRA.eval (dispatch tag i bs) xs = Aperture.PRA.eval ((bs[j]?).getD .zero) xs := by
  induction bs generalizing i j with
  | nil => rfl
  | cons a bs ih =>
    cases j with
    | zero =>
      unfold dispatch
      rw [eqIfSame _ _ _ _ xs (by rw [numPRE,h,Nat.add_zero])]
      rfl
    | succ j =>
      unfold dispatch
      rw [eqIfDiff _ _ _ _ xs]
      · exact ih (i+1) j (by rw [h]; congr 1;omega)
      · intro e
        rw [numPRE,h] at e
        have h := litInjective _ _ e
        omega

theorem bitEqE (a b : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (bitEq a b) xs = if Aperture.PRA.eval a xs=Aperture.PRA.eval b xs then O else Z := by
  unfold bitEq
  split
  · rw [eqIfSame _ _ _ _ _ (by assumption),numPRE]
    rfl
  · rw [eqIfDiff _ _ _ _ _ (by assumption),Equations.zero]

theorem bitLeE (a b : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (bitLe a b) xs = if Aperture.PRA.eval a xs≤ₚ Aperture.PRA.eval b xs then O else Z := by
  unfold bitLe LEq
  rw [chooseE,subE,numPRE,Equations.zero]
  split
  · rw [show Aperture.PRA.eval a xs ⊖ₚ Aperture.PRA.eval b xs=Z from by assumption,condZ]
    rfl
  · rw [condNZ (by assumption)]

theorem bitAndE (a b : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (bitAnd a b) xs=cond (Aperture.PRA.eval a xs) Z (Aperture.PRA.eval b xs) := by rw [bitAnd,chooseE,Equations.zero]

theorem litEqIff (a b : Nat) : ((lit a : M)=lit b) ↔ a=b :=
  ⟨litInjective _ _,congrArg lit⟩
theorem fieldPackListM (fs : List M) (i : Nat) :
    fieldM i ((modelCodec : RecordCodec M).pack fs)=(fs[i]?).getD Z := by
  induction fs generalizing i with
  | nil =>
    induction i with
    | zero => change head Z=Z;rw [head,predZ,fstZ]
    | succ n ih =>
      change head (RecordCodec.tailIter tail n (tail Z))=Z
      have ht : tail (Z:M)=Z := by rw [tail,predZ,sndZ]
      rw [ht]
      exact ih
  | cons a fs ih =>
    cases i with
    | zero => exact headCons _ _
    | succ i =>
      change head (RecordCodec.tailIter tail i (tail (consN a ((modelCodec : RecordCodec M).pack fs))))=_
      rw [tailCons]
      exact ih i

theorem fieldNodeListM (t : Nat) (fs : List M) (i : Nat) :
    fieldM i (nodeM t fs) = (((lit t : M)::fs)[i]?).getD Z := fieldPackListM _ _

theorem modelPrevNode (f : PR 2) (t : Nat) (fs : List M) (i : Nat) (x : M)
    (hx : ((lit t : M)::fs)[i]?=some x) :
    at2 (PRCourse.prev (field i (.proj 0))) (nodeM t fs) (PRCourse.tableM f (nodeM t fs)) = PRCourse.courseM f x := by
  have he : at2 (field i (.proj 0)) (nodeM t fs) (PRCourse.tableM f (nodeM t fs))=x := by
    unfold at2
    rw [fieldE',Equations.proj]
    change fieldM i (nodeM t fs)=_
    rw [fieldNodeListM,hx];rfl
  have hl : x<ₚ nodeM t fs := packMemberLt _ _ (List.mem_of_getElem? hx)
  rw [PRCourse.prevCorrectM f _ _ (by rw [he];exact hl),he]

def majorM (w : M) := at1 majorPR w
def widthM (e : M) := at1 widthPR e

theorem majorNode0 (n : M) : majorM (nodeM 0 [n]) = nodeM 1 [n] := by
  change PRCourse.courseM majorStep (nodeM 0 [n]) = _
  rw [PRCourse.courseEqM]
  let w := nodeM 0 [n]
  let tab := PRCourse.tableM majorStep w
  change at2 majorStep w tab = _
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  change (if fieldM 0 w=(lit 0 : M) then nodeM 1 [fieldM 1 w] else _) = _
  simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]

theorem majorNode1 (e env : M) : majorM (nodeM 1 [e,env])=nodeM 0 [e,majorM env] := by
  change PRCourse.courseM majorStep (nodeM 1 [e,env]) = _
  rw [PRCourse.courseEqM]
  let w := nodeM 1 [e,env]
  let tab := PRCourse.tableM majorStep w
  change at2 majorStep w tab=_
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  change (if fieldM 0 w=(lit 0 : M) then _ else if fieldM 0 w=lit 1 then nodeM 0 [fieldM 1 w,at2 (PRCourse.prev (field 2 (.proj 0))) w tab] else _)=_
  simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litEqIff,eq_self,ite_true,Nat.one_ne_zero,ite_false]
  rw [show at2 (PRCourse.prev (field 2 (.proj 0))) w tab = PRCourse.courseM majorStep env from modelPrevNode majorStep 1 [e,env] 2 env rfl]
  rfl

theorem majorNode2 (n f : M) : majorM (nodeM 2 [n,f])=nodeM 2 [n,majorM f] := by
  change PRCourse.courseM majorStep (nodeM 2 [n,f])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 2 [n,f]
  let tab := PRCourse.tableM majorStep z
  change at2 majorStep z tab=_
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  have ht : fieldM 0 z=(lit 2 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
  change nodeM 2 [fieldM 1 z,at2 (PRCourse.prev (field 2 (.proj 0))) z tab]=_
  rw [show fieldM 1 z=n by simp [z,fieldNodeListM],show at2 (PRCourse.prev (field 2 (.proj 0))) z tab = PRCourse.courseM majorStep f from modelPrevNode majorStep 2 [n,f] 2 f rfl]
  rfl

theorem majorNode3 (h i steps child : M) : majorM (nodeM 3 [h,i,steps,child])=nodeM 3 [h] := by
  change PRCourse.courseM majorStep (nodeM 3 [h,i,steps,child])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 3 [h,i,steps,child]
  let tab := PRCourse.tableM majorStep z
  change at2 majorStep z tab=_
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  have ht : fieldM 0 z=(lit 3 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
  rw [show fieldM 1 z=h by simp [z,fieldNodeListM]]

theorem majorNode4  : majorM (nodeM 4 [])=(Z:M) := by
  change PRCourse.courseM majorStep (nodeM 4 [])=_
  rw [PRCourse.courseEqM]
  let z : M := nodeM 4 []
  let tab := PRCourse.tableM majorStep z
  change at2 majorStep z tab=_
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  have ht : fieldM 0 z=(lit 4 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self]
  rw [Equations.zero]

theorem majorNode5 (w env : M) : majorM (nodeM 5 [w,env])=consN (majorM w) (majorM env) := by
  change PRCourse.courseM majorStep (nodeM 5 [w,env])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 5 [w,env]
  let tab := PRCourse.tableM majorStep z
  change at2 majorStep z tab=_
  unfold at2 majorStep
  simp only [eqIfE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE,mkPRE,List.map_cons,List.map_nil]
  have ht : fieldM 0 z=(lit 5 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,ite_false,ite_true,eq_self]
  rw [incE,pairE]
  change consN (at2 (PRCourse.prev (field 1 (.proj 0))) z tab) (at2 (PRCourse.prev (field 2 (.proj 0))) z tab)=_
  rw [show at2 (PRCourse.prev (field 1 (.proj 0))) z tab = PRCourse.courseM majorStep w from modelPrevNode majorStep 5 [w,env] 1 w rfl,
    show at2 (PRCourse.prev (field 2 (.proj 0))) z tab = PRCourse.courseM majorStep env from modelPrevNode majorStep 5 [w,env] 2 env rfl]
  rfl

def maxM (a b : M) : M := cond (b ⊖ₚ a) a b
theorem maxE (a b : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (maxPR a b) xs=maxM (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) := by
  rw [maxPR,ltIf,chooseE,subE]
  rfl

theorem widthNode0 (i : M) : widthM (nodeM 0 [i])=S i := by
  change PRCourse.courseM widthStep (nodeM 0 [i])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 0 [i]
  let tab := PRCourse.tableM widthStep z
  change at2 widthStep z tab=_
  unfold at2 widthStep
  simp only [eqIfE',fieldE',numPRE,Equations.proj,push,Fin.cases_zero,incE]
  change (if fieldM 0 z=(lit 0 : M) then S (fieldM 1 z) else _)=_
  simp only [z,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]

theorem widthNode1 (b : M) : widthM (nodeM 1 [b])=P (widthM b) := by
  change PRCourse.courseM widthStep (nodeM 1 [b])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 1 [b]
  let tab := PRCourse.tableM widthStep z
  change at2 widthStep z tab=_
  unfold at2 widthStep
  simp only [eqIfE',fieldE',numPRE,Equations.proj,push,Fin.cases_zero,incE]
  have ht : fieldM 0 z=(lit 1 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
  rw [oneE,predE]
  change P (at2 (PRCourse.prev (field 1 (.proj 0))) z tab)=_
  rw [show at2 (PRCourse.prev (field 1 (.proj 0))) z tab=PRCourse.courseM widthStep b from modelPrevNode widthStep 1 [b] 1 b rfl]
  rfl

theorem widthNode2 (f x : M) : widthM (nodeM 2 [f,x])=maxM (widthM f) (widthM x) := by
  change PRCourse.courseM widthStep (nodeM 2 [f,x])=_
  rw [PRCourse.courseEqM]
  let z := nodeM 2 [f,x]
  let tab := PRCourse.tableM widthStep z
  change at2 widthStep z tab=_
  unfold at2 widthStep
  simp only [eqIfE',fieldE',numPRE,Equations.proj,push,Fin.cases_zero,incE]
  have ht : fieldM 0 z=(lit 2 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
  rw [maxE]
  change maxM (at2 (PRCourse.prev (field 1 (.proj 0))) z tab) (at2 (PRCourse.prev (field 2 (.proj 0))) z tab)=_
  rw [show at2 (PRCourse.prev (field 1 (.proj 0))) z tab=PRCourse.courseM widthStep f from modelPrevNode widthStep 2 [f,x] 1 f rfl,
    show at2 (PRCourse.prev (field 2 (.proj 0))) z tab=PRCourse.courseM widthStep x from modelPrevNode widthStep 2 [f,x] 2 x rfl]
  rfl

theorem widthNode3 : widthM (nodeM 3 [])=(Z:M) := by
  change PRCourse.courseM widthStep (nodeM 3 [])=_
  rw [PRCourse.courseEqM]
  let z : M := nodeM 3 []
  let tab := PRCourse.tableM widthStep z
  change at2 widthStep z tab=_
  unfold at2 widthStep
  simp only [eqIfE',fieldE',numPRE,Equations.proj,push,Fin.cases_zero,incE]
  have ht : fieldM 0 z=(lit 3 : M) := by simp [z,fieldNodeListM]
  rw [ht]
  simp only [litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,Equations.zero]

#print axioms widthNode2
#print axioms majorNode5
#print axioms majorNode1
#print axioms modelPrevNode
#print axioms dispatchE
#print axioms fieldNodeM
#print axioms nodeFieldLt
end FiniteTrace.LazyNumeric

