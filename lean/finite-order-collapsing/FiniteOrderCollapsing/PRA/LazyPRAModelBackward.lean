import FiniteOrderCollapsing.PRA.LazyPRASemanticEnv
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}
def backM (s d : M) := at2 backwardPR s d

def backAppM (s d : M) :=
 let e := fieldM 1 d
 let env := fieldM 2 d
 let f := verifyM (fieldM 1 s) (nodeM 1 [fieldM 1 e,env])
 let x := verifyM (fieldM 2 s) (nodeM 1 [fieldM 2 e,env])
 if fieldM 0 d=lit 1 then if fieldM 0 e=lit 2 then
   if f=Z then Z else if x=Z then Z else S (nodeM 3 [P f,P x])
 else Z else Z
def backClosM (d : M) :=
 let f := fieldM 1 d
 let x := fieldM 2 d
 if fieldM 0 d=lit 3 then if fieldM 0 f=Z then S (nodeM 1 [fieldM 1 f,consN x (fieldM 2 f)]) else Z else Z
def backIterM (d : M) :=
 let f := fieldM 1 d
 let x := fieldM 2 d
 if fieldM 0 d=lit 3 then if fieldM 0 f=lit 2 then S (nodeM 4 [fieldM 1 f,fieldM 2 f,nodeM 0 [x]]) else Z else Z
def backAccumM (s d : M) :=
 let n := fieldM 1 d
 let f := fieldM 2 d
 let x := fieldM 3 d
 let y := verifyM (fieldM 1 s) (nodeM 4 [P n,f,x])
 if fieldM 0 d=lit 4 then if n=Z then Z else if fieldM 0 x=Z then
   if y=Z then Z else S (nodeM 3 [f,P y]) else Z else Z
def backJoinedM (s d : M) :=
 let s' := fieldM 1 s
 let f := fieldM 1 d
 let x := fieldM 2 d
 let h := fieldM 1 s'
 let i := fieldM 2 s'
 let selected := fieldM 4 s'
 let arg := fieldM 5 s'
 let y := verifyM (fieldM 3 s') (nodeM 5 [h,i])
 if fieldM 0 d=lit 3 then if fieldM 0 f=lit 3 then
   if fieldM 1 f=h then if x=arg then if y=S selected then S (nodeM 3 [selected,arg]) else Z else Z else Z else Z else Z

theorem descE (tag : Nat) (fs : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (descPR tag fs) xs=S (nodeM tag (fs.map fun f => Aperture.PRA.eval f xs)) := by rw [descPR,incE,mkPRE]

theorem backAppE (s d : M) : at2 backwardAppPR s d=backAppM s d := by
  unfold at2 backwardAppPR backAppM
  simp only [eqIfE',chooseE,condIf,descE,twoE,oneE,numPRE,predE,mkPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem backClosE (s d : M) : at2 backwardClosurePR s d=backClosM d := by
  unfold at2 backwardClosurePR backClosM
  simp only [eqIfE',chooseE,condIf,descE,numPRE,consPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
theorem backIterE (s d : M) : at2 backwardIteratorPR s d=backIterM d := by
  unfold at2 backwardIteratorPR backIterM
  simp only [eqIfE',descE,numPRE,mkPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
theorem backAccumE (s d : M) : at2 backwardAccumPR s d=backAccumM s d := by
  unfold at2 backwardAccumPR backAccumM
  simp only [eqIfE',chooseE,condIf,descE,twoE,oneE,numPRE,predE,mkPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem backJoinedE (s d : M) : at2 backwardJoinedPR s d=backJoinedM s d := by
  unfold at2 backwardJoinedPR backJoinedM
  simp only [eqIfE',descE,twoE,incE,numPRE,mkPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem backwardE (s d : M) : backM s d=
  selectM (fieldM 0 s) 0 [backAppM s d,backClosM d,backIterM d,backAccumM s d,backJoinedM s d] := by
  unfold backM at2 backwardPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]
  change selectM _ _ [at2 backwardAppPR s d,at2 backwardClosurePR s d,at2 backwardIteratorPR s d,at2 backwardAccumPR s d,at2 backwardJoinedPR s d]=_
  rw [backAppE,backClosE,backIterE,backAccumE,backJoinedE]


def revM (p : M) := at1 revPR p
theorem revEM (p : M) : revM p=scanAccM (width p) p Z := by
  unfold revM at1 revPR
  simp only [oneE,twoE,gE,pairE,Equations.proj,Equations.zero,push,Fin.cases_zero,iterE]
  change scanAccM p p Z=_
  rw [scanPadM (widthLe p)]
theorem revWidthM (p : M) : width (revM p)=width p := by rw [revEM,scanWidthM _ _ _ (leR _),widthNil,addZ]
theorem revSlotM {p i : M} (h : i<ₚ width p) :
    slot i (revM p)=slot (width p⊖ₚ S i) p := by rw [revEM,scanSlotFrontM (leR _) h]
theorem revNilM : revM (Z:M)=Z := by rw [revEM,widthNil,scanZeroM]

theorem revConsM (a p : M) : revM (consN a p)=appendM (revM p) (consN a Z) := by
  apply sameRows
  · rw [revWidthM,widthCons,appendWidthM,revWidthM,widthCons,widthNil,addS,addZ]
  · intro i hi
    rw [revWidthM,widthCons] at hi
    rw [revSlotM (by rw [widthCons];exact hi),widthCons]
    rcases leOrLt (width p) i with hr|hl
    · have he : i=width p := by
        rcases ltOrEq hr with hlt|he
        · exact False.elim (notLT _ (leTrans hlt (lePred hi)))
        · exact he.symm
      subst i
      rw [subSS,subSelf,slotZ,appendSlotR (by rw [revWidthM];exact leR _),revWidthM,subSelf,slotZ]
    · rw [appendSlotL (by rw [revWidthM];exact hl),revSlotM hl,subSS,ltDiff hl]
      -- width p - i equals S(width p - (i+1))
      rw [slotS]

theorem revAppendM (p q : M) : revM (appendM p q)=appendM (revM q) (revM p) := by
  let n := width p
  have h : ∀ i, i≤ₚ n → revM (appendM (drop (n⊖ₚ i) p) q)=appendM (revM q) (revM (drop (n⊖ₚ i) p)) := by
    refine Model.induction _ (by unfold n revM appendM drop;pra_matrix) ?_ ?_
    · intro _
      rw [subZ,show n=width p from rfl,widthEnd,appendNilM,revNilM,appendRightNilM]
    · intro i ih hi
      let j := n⊖ₚ S i
      have hn : drop j p≠Z := bounds.mp (reflectLt hi)
      have he := consDecode hn
      change revM (appendM (drop j p) q)=appendM (revM q) (revM (drop j p))
      rw [←he,appendConsM,revConsM,revConsM,←dropS]
      rw [show revM (appendM (drop (S j) p) q)=appendM (revM q) (revM (drop (S j) p)) from
        by simpa only [j,ltDiff hi] using ih (leTrans (leStep _) hi)]
      rw [appendAssocM]
  have he := h n (leR n)
  rw [subSelf,dropZ] at he
  exact he

def backItemPR : PR 2 := chooseZero (.proj 1) .zero (two backwardPR (.proj 0) (one pred (.proj 1)))
def backItemM (s d : M) := at2 backItemPR s d
theorem backItemE (s d : M) : backItemM s d=if d=Z then Z else backM s (P d) := by
  unfold backItemM at2 backItemPR
  simp only [chooseE,condIf,twoE,oneE,predE,Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl

theorem backwardStepE (s : M) :
    at1 backwardStepPR s=if F s=Z then s else pairN (tail (F s)) (if G s=Z then Z else backM (head (F s)) (P (G s))) := by
  unfold at1 backwardStepPR
  simp only [chooseE,condIf,oneE,twoE,headE,tailE,predE,fE,gE,pairE,Equations.proj,Equations.zero,push,Fin.cases_zero]
  rfl
theorem backFoldEq : FoldEquation (M:=M) backwardStepPR backItemPR := by intro s;rw [backwardStepE,show at2 backItemPR (head (F s)) (G s)=_ from backItemE _ _]

def backFoldM (p d : M) := foldM backwardStepPR (revM p) d
def backChainM (p d : M) := at2 backwardChainPR p d
theorem backChainEM (p d : M) : backChainM p d=backFoldM p (S d) := by
  unfold backChainM at2 backwardChainPR
  simp only [oneE,twoE,gE,pairE,incE,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,iterE]
  change G (foldStateM backwardStepPR p (revM p) (S d))=foldM backwardStepPR (revM p) (S d)
  rw [foldWidthM backFoldEq,foldPadM backFoldEq (by rw [revWidthM];exact widthLe _)]

theorem backFoldNil (d : M) : backFoldM Z d=d := by rw [backFoldM,revNilM,foldNilM]
theorem backFoldCons (s p d : M) : backFoldM (consN s p) d=backItemM s (backFoldM p d) := by
  unfold backFoldM
  rw [revConsM,foldAppendM backFoldEq,foldConsM backFoldEq,foldNilM]
  rfl
theorem backFoldAppend (p q d : M) : backFoldM (appendM p q) d=backFoldM p (backFoldM q d) := by unfold backFoldM;rw [revAppendM,foldAppendM backFoldEq]

theorem backFoldZero (p : M) : backFoldM p Z=Z := by
  unfold backFoldM foldM
  refine Model.induction (fun i => G (foldStateM backwardStepPR i (revM p) Z)=Z)
     (by unfold foldStateM revM;pra_matrix) ?_ ?_ (revM p)
  · rw [foldStateM,runZ,sndPair]
  · intro i ih
    unfold foldStateM
    rw [runS]
    change G (at1 backwardStepPR (foldStateM backwardStepPR i (revM p) Z))=Z
    rw [backwardStepE,ih]
    split
    · exact ih
    · simp only [eq_self,ite_true,sndPair]

theorem backChainNil (d : M) : backChainM Z d=S d := by rw [backChainEM,backFoldNil]
theorem backChainCons (s p d : M) : backChainM (consN s p) d=backItemM s (backChainM p d) := by rw [backChainEM,backFoldCons,backChainEM]
theorem backChainAppend (p q d : M) :
    backChainM (appendM p q) d=if backChainM q d=Z then Z else backChainM p (P (backChainM q d)) := by
  rw [backChainEM,backFoldAppend,← backChainEM]
  split
  · rename_i h;rw [h,backFoldZero]
  · rename_i h
    rw [backChainEM p]
    rw [pos h]

#print axioms revAppendM
#print axioms backChainCons
#print axioms backChainAppend

#print axioms backwardE
end
end FiniteTrace.LazyNumeric

