import FiniteOrderCollapsing.PRA.LazyPRAGeometryShape
import FiniteOrderCollapsing.PRA.LazyPRAGeometryMarker
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem shapeZero : shapeW (Z:M) := shapeNum Z (fieldZeroM 0)
theorem shapeEnvNil : shapeEnv (nodeM 4 [] : M) := shapeNil _ (by simp [fieldNodeListM])
theorem shapeNumNode (n : M) : shapeW (nodeM 0 [n]) := shapeNum _ (by simp [fieldNodeListM])

theorem shapeEnvTailE (e : M) : at1 envTailPR e=if fieldM 0 e=lit 5 then fieldM 2 e else nodeM 4 [] := by
  unfold at1 envTailPR envNilPR
  simp only [eqIfE',numPRE,mkPRE,fieldE',Equations.proj,push,Fin.cases_zero,List.map_nil]
theorem shapeEnvHeadE (e : M) : at1 envHeadPR e=if fieldM 0 e=lit 5 then fieldM 1 e else Z := by
  unfold at1 envHeadPR
  simp only [eqIfE',numPRE,fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero]
theorem shapeTail (e : M) (h : shapeEnv e) : shapeEnv (at1 envTailPR e) := by
  rw [shapeEnvTailE];split
  · rename_i ht;exact (shapeEConsInv e h ht).2
  · exact shapeEnvNil
theorem shapeHead (e : M) (h : shapeEnv e) : shapeW (at1 envHeadPR e) := by
  rw [shapeEnvHeadE];split
  · rename_i ht;exact (shapeEConsInv e h ht).1
  · exact shapeZero
theorem shapeEnvRun (e n : M) (h : shapeEnv e) : shapeEnv (run envTailPR n e) := by
  refine Model.induction (fun i => shapeEnv (run envTailPR i e)) (by unfold shapeEnv shapeM fieldM;pra_matrix) ?_ ?_ n
  · rw [runZ];exact h
  · intro i ih;rw [runS];exact shapeTail _ ih
theorem shapeEnvGet (i env : M) (h : shapeEnv env) : shapeW (envGetM i env) := by
  unfold envGetM at2 envGetPR
  rw [oneE,twoE,Equations.proj,Equations.proj]
  exact shapeHead _ (shapeEnvRun _ _ h)

theorem shapeScanE (s : M) : at1 envScanStep s=
  if fieldM 0 (F s)=lit 5 then pairN (fieldM 2 (F s)) (nodeM 5 [fieldM 1 (F s),G s]) else s := by
  unfold at1 envScanStep envConsPR
  simp only [eqIfE',numPRE,fieldE',oneE,fE,gE,Equations.proj,push,Fin.cases_zero,pairE,mkPRE,List.map_cons,List.map_nil]

theorem shapeScan (s : M) (h : shapeEnv (F s) ∧ shapeEnv (G s)) :
    shapeEnv (F (at1 envScanStep s)) ∧ shapeEnv (G (at1 envScanStep s)) := by
  rw [shapeScanE];split
  · rename_i ht
    rw [fstPair,sndPair]
    have hh := shapeEConsInv _ h.1 ht
    exact ⟨hh.2,shapeCons _ _ hh.1 h.2⟩
  · exact h
theorem shapeScanRun (e a n : M) (h : shapeEnv e) (ha : shapeEnv a) :
    shapeEnv (F (run envScanStep n (pairN e a))) ∧ shapeEnv (G (run envScanStep n (pairN e a))) := by
  refine Model.induction (fun i => shapeEnv (F (run envScanStep i (pairN e a))) ∧ shapeEnv (G (run envScanStep i (pairN e a))))
    (by unfold shapeEnv shapeM fieldM;pra_matrix) ?_ ?_ n
  · rw [runZ,fstPair,sndPair];exact ⟨h,ha⟩
  · intro i ih;rw [runS];exact shapeScan _ ih

theorem envTakeE (n e : M) :
    envTakeM n e=G (run envScanStep n (pairN (G (run envScanStep n (pairN e (nodeM 4 [])))) (nodeM 4 []))) := by
  unfold envTakeM at2 envTakePR envNilPR
  simp only [oneE,twoE,gE,pairE,mkPRE,List.map_nil,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem shapeEnvTake (n e : M) (h : shapeEnv e) : shapeEnv (envTakeM n e) := by
  rw [envTakeE]
  exact (shapeScanRun _ _ _ (shapeScanRun _ _ _ h shapeEnvNil).2 shapeEnvNil).2


def shapeAnswer (a : M) := shapeW (fieldM 1 a)

theorem shapeAnsBuild (w n : M) (h : shapeW w) : shapeAnswer (answerM w n) := by
  simpa only [shapeAnswer,answerM,fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using h
theorem shapeAnsZero : shapeAnswer (Z:M) := by unfold shapeAnswer;rw [fieldZeroM];exact shapeZero

theorem finishOneE (s a : M) :
 at2 finishOnePR s a =
 let w := fieldM 1 a
 let c := fieldM 2 a
 let j := fieldM 1 s
 let i := fieldM 2 s
 let four := lit 4
 let join := nodeM 3 [nodeM 1 [fieldM 1 j,fieldM 5 j],fieldM 2 j,(fieldM 3 j⊕ₚ c)⊕ₚ four,w]
 selectM (fieldM 0 s) 0 [
   answerM w (((j⊕ₚ i)⊕ₚ c)⊕ₚ four),
   answerM w (S c),answerM w (S c),answerM w ((j⊕ₚ c)⊕ₚ four),
   answerM join O] := by
 unfold at2 finishOnePR
 simp only [dispatchAllE,answerE,mkPRE,addE,incE,numPRE,fieldE',Equations.proj,push,Fin.cases_zero,
   show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,List.map_cons,List.map_nil,O,lit]

omit [Model M] in
theorem selectProperty (Q : M → Prop) (hz : Q Z) (tag : M) (i : Nat) (xs : List M) (h : ∀ x∈xs, Q x) :
    Q (selectM tag i xs) := by
  induction xs generalizing i with
  | nil => exact hz
  | cons a as ih =>
    simp only [selectM];split
    · exact h a (List.mem_cons_self)
    · exact ih (i+1) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem shapeFinishOne (s a : M) (h : shapeAnswer a) : shapeAnswer (at2 finishOnePR s a) := by
  rw [finishOneE]
  apply selectProperty _ shapeAnsZero
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h1|h1|h1|h1|h1 <;> rw [h1]
  · exact shapeAnsBuild _ _ h
  · exact shapeAnsBuild _ _ h
  · exact shapeAnsBuild _ _ h
  · exact shapeAnsBuild _ _ h
  · exact shapeAnsBuild _ _ (shapeJoin _ _ _ _ h)

theorem finishStepE (s : M) : at1 finishStepPR s =
  if F s=Z then s else pairN (tail (F s)) (at2 finishOnePR (head (F s)) (G s)) := by
  unfold at1 finishStepPR
  simp only [chooseE,condIf,oneE,twoE,pairE,headE,tailE,fE,gE,Equations.proj,push,Fin.cases_zero]
theorem shapeFinishStep (s : M) (h : shapeAnswer (G s)) : shapeAnswer (G (at1 finishStepPR s)) := by
  rw [finishStepE]
  split
  · exact h
  · rw [sndPair];exact shapeFinishOne _ _ h

theorem finishE (p a : M) : finishM p a = G (run finishStepPR p (pairN p a)) := by
  unfold finishM at2 finishPR
  simp only [oneE,twoE,gE,pairE,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,iterE]

theorem shapeFinish (p a : M) (h : shapeAnswer a) : shapeAnswer (finishM p a) := by
  rw [finishE]
  refine Model.induction (fun n => shapeAnswer (G (run finishStepPR n (pairN p a))))
    (by unfold shapeAnswer shapeW shapeM fieldM;pra_matrix) ?_ ?_ p
  · rw [runZ,sndPair];exact h
  · intro i ih;rw [runS];exact shapeFinishStep _ ih


def openShapeStateM (w x r p k : M) := nodeM 0 [w,x,r,p,k]
def openNextM (s : M) :=
  let w := fieldM 1 s
  let x := fieldM 2 s
  let r := fieldM 3 s
  let p := fieldM 4 s
  let k := fieldM 5 s
  let h := fieldM 1 w
  let i := fieldM 2 w
  let steps := fieldM 3 w
  let child := fieldM 4 w
  if fieldM 0 w=lit 3 then
    openShapeStateM child x (nodeM 0 [steps,Z])
      (appendM p (consN (nodeM 0 [Z,r]) (consN (nodeM 0 [i,zeroReceiptM]) Z)))
      (consN (nodeM 0 [h,i,steps,majorM child,x]) k)
  else s

theorem openStepE (s : M) : at1 openStepPR s=openNextM s := by
  unfold at1 openStepPR openNextM
  simp only [eqIfE',numPRE,fieldE',Equations.proj,push,Fin.cases_zero,mkPRE,
    List.map_cons,List.map_nil,Equations.zero,oneE,twoE,packE,consPRE]
  rfl
theorem openEM (w x r : M) : openM w x r=run openStepPR w (openShapeStateM w (majorM x) r Z Z) := by
  unfold openM at3 openPR
  simp only [twoE,mkPRE,List.map_cons,List.map_nil,Equations.proj,Equations.zero,push,Fin.cases_zero,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,iterE]
  rfl

theorem openStepShape (s : M) (h : shapeW (fieldM 1 s)) :
    shapeW (fieldM 1 (at1 openStepPR s)) ∧
      (if fieldM 0 (fieldM 1 s)=lit 3 then fieldM 1 (at1 openStepPR s)<ₚ fieldM 1 s else at1 openStepPR s=s) := by
  rw [openStepE]
  unfold openNextM
  split
  · rename_i ht
    have hh := shapeWJoinInv _ h ht
    simp only [openShapeStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ht,ite_true]
    exact ⟨hh.2,hh.1⟩
  · rename_i ht
    simp only [ht,ite_false];exact ⟨h,trivial⟩

theorem openFuel (w x r : M) (h : shapeW w) :
    let init := openShapeStateM w x r Z Z
    ∀ n : M, shapeW (fieldM 1 (run openStepPR n init)) ∧
      (fieldM 0 (fieldM 1 (run openStepPR n init))=lit 3 → fieldM 1 (run openStepPR n init)≤ₚ w⊖ₚ n) := by
  dsimp only
  let ini := openShapeStateM w x r Z Z
  intro n
  refine Model.induction (fun i => shapeW (fieldM 1 (run openStepPR i ini)) ∧
      (fieldM 0 (fieldM 1 (run openStepPR i ini))=lit 3 → fieldM 1 (run openStepPR i ini)≤ₚ w⊖ₚ i))
      (by unfold shapeW shapeM fieldM;pra_matrix) ?_ ?_ n
  · rw [runZ]
    simp only [ini,openShapeStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,subZ]
    exact ⟨h,fun _ => leR _⟩
  · intro i ih
    rw [runS]
    let s := run openStepPR i ini
    have hh := openStepShape s ih.1
    refine ⟨hh.1,?_⟩
    intro ht
    by_cases h3 : fieldM 0 (fieldM 1 s)=lit 3
    · have hl : fieldM 1 (at1 openStepPR s)<ₚ fieldM 1 s := by simpa only [h3,ite_true] using hh.2
      have hp := ih.2 h3
      have hb : w⊖ₚ i≠Z := by intro e;rw [e] at hp;exact noSuccZ _ (leTrans hl hp)
      rw [subS]
      apply lePred
      rw [pos hb]
      exact leTrans hl hp
    · have hs : at1 openStepPR s=s := by simpa only [h3,ite_false] using hh.2
      exact False.elim (h3 (hs ▸ ht))

theorem shapeOpenM (f x r : M) (h : shapeW f) :
    shapeW (fieldM 1 (openM f x r)) ∧
    (fieldM 0 (fieldM 1 (openM f x r))=lit 0 ∨ fieldM 0 (fieldM 1 (openM f x r))=lit 1 ∨ fieldM 0 (fieldM 1 (openM f x r))=lit 2) := by
  rw [openEM]
  have hh := openFuel f (majorM x) r h f
  have hn : fieldM 0 (fieldM 1 (run openStepPR f (openShapeStateM f (majorM x) r Z Z)))≠lit 3 := by
    intro ht
    have hl := hh.2 ht
    rw [subSelf] at hl
    have hz : fieldM 1 (run openStepPR f (openShapeStateM f (majorM x) r Z Z))=Z := by
      simpa only [LEq,subZ] using hl
    rw [hz,fieldZeroM] at ht
    exact (litEqIff 0 3).mp ht |> (by decide : (0:Nat)≠3)
  refine ⟨hh.1,?_⟩
  rcases shapeWTag _ hh.1 with h0|h1|h2|h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · exact False.elim (hn h3)

#print axioms shapeOpenM
#print axioms shapeFinish
#print axioms shapeEnvGet
#print axioms shapeEnvTake
end
end FiniteTrace.LazyNumeric

