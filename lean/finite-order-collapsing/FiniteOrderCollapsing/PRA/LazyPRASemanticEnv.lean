import FiniteOrderCollapsing.PRA.LazyPRASemanticWitness
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem nodeNonzero (t : Nat) (fs : List M) : nodeM t fs≠(Z:M) := Equations.nz _
theorem semWNonzero (w : M) (h : semW w) : w≠Z := by cases semWInv w h <;> exact nodeNonzero _ _
theorem semEnvTail (e : M) (he : semEnv e) :
    semEnv (at1 envTailPR e) ∧ majorM (at1 envTailPR e)=tail (majorM e) := by
  cases semEnvInv e he with
  | nil =>
    rw [shapeEnvTailE]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 4≠5 by decide,ite_false,majorNode4,tail,predZ,sndZ]
    exact ⟨semNil,trivial⟩
  | cons x e hx hed =>
    rw [shapeEnvTailE]
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true,majorNode5,tailCons]
    exact ⟨hed,trivial⟩
theorem semEnvDrop (e i : M) (he : semEnv e) :
    semEnv (run envTailPR i e) ∧ majorM (run envTailPR i e)=drop i (majorM e) := by
  refine Model.induction (fun j => semEnv (run envTailPR j e) ∧ majorM (run envTailPR j e)=drop j (majorM e))
    (by unfold semEnv semM fieldM majorM drop;pra_matrix) ?_ ?_ i
  · rw [runZ,dropZ];exact ⟨he,rfl⟩
  · intro j ih
    rw [runS,dropS,← ih.2]
    exact semEnvTail _ ih.1

theorem semEnvGetM (e i : M) (he : semEnv e) (hi : i<ₚ width (majorM e)) :
    semW (envGetM i e) ∧ majorM (envGetM i e)=slot i (majorM e) := by
  have hp := semEnvDrop e i he
  have hz : majorM (run envTailPR i e)≠Z := hp.2 ▸ bounds.mp hi
  unfold envGetM at2 envGetPR
  rw [oneE,twoE,Equations.proj,Equations.proj]
  change semW (at1 envHeadPR (run envTailPR i e)) ∧ majorM (at1 envHeadPR (run envTailPR i e))=slot i (majorM e)
  generalize hv : run envTailPR i e=v at hp hz ⊢
  have hm := hp.2
  cases semEnvInv v hp.1 with
  | nil => rw [majorNode4] at hz;contradiction
  | cons x ev hx hev =>
    rw [shapeEnvHeadE]
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]
    rw [← show head (drop i (majorM e))=slot i (majorM e) from rfl,← hm,majorNode5,headCons]
    exact ⟨hx,rfl⟩

def envScanM (n e a : M) := run envScanStep n (pairN e a)
theorem semScanStep (s : M) (he : semEnv (F s)) (ha : semEnv (G s)) :
    semEnv (F (at1 envScanStep s)) ∧ semEnv (G (at1 envScanStep s)) ∧
    pairN (majorM (F (at1 envScanStep s))) (majorM (G (at1 envScanStep s))) =
      at1 scanStep (pairN (majorM (F s)) (majorM (G s))) := by
  rw [shapeScanE]
  generalize hf : F s=v at he ⊢
  cases semEnvInv v he with
  | nil =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 4≠5 by decide,ite_false,majorNode4]
    rw [scanStepM]
    simp only [eq_self,ite_true]
    rw [hf,majorNode4]
    exact ⟨semNil,ha,rfl⟩
  | cons x e hx hed =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true,fstPair,sndPair]
    refine ⟨hed,semCons _ _ hx ha,?_⟩
    rw [majorNode5,majorNode5,scanStepM,headCons,tailCons]
    simp only [show consN (majorM x) (majorM e)≠Z from Equations.nz _,ite_false]

theorem semScanRun (n e a : M) (he : semEnv e) (ha : semEnv a) :
    semEnv (F (envScanM n e a)) ∧ semEnv (G (envScanM n e a)) ∧
    pairN (majorM (F (envScanM n e a))) (majorM (G (envScanM n e a))) =
       scanStateM n (majorM e) (majorM a) := by
  refine Model.induction (fun j => semEnv (F (envScanM j e a)) ∧ semEnv (G (envScanM j e a)) ∧
    pairN (majorM (F (envScanM j e a))) (majorM (G (envScanM j e a))) = scanStateM j (majorM e) (majorM a))
    (by unfold semEnv semM fieldM majorM envScanM scanStateM;pra_matrix) ?_ ?_ n
  · simp only [envScanM,scanStateM,runZ,fstPair,sndPair];exact ⟨he,ha,trivial⟩
  · intro j ih
    unfold envScanM scanStateM
    rw [runS,runS]
    change semEnv (F (at1 envScanStep (envScanM j e a))) ∧ semEnv (G (at1 envScanStep (envScanM j e a))) ∧
      _=at1 scanStep (scanStateM j (majorM e) (majorM a))
    have hh := semScanStep _ ih.1 ih.2.1
    exact ⟨hh.1,hh.2.1,hh.2.2.trans (congrArg (at1 scanStep) ih.2.2)⟩

theorem takeEM (n w : M) : takeM n w=scanAccM n (scanAccM n w Z) Z := by
  unfold takeM at2 takePR
  simp only [oneE,twoE,gE,pairE,Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,iterE]
  rfl

theorem semEnvTakeM (e n : M) (he : semEnv e) :
    semEnv (envTakeM n e) ∧ majorM (envTakeM n e)=takeM n (majorM e) := by
  rw [envTakeE,takeEM]
  let a := G (envScanM n e (nodeM 4 []))
  have h := semScanRun n e (nodeM 4 []) he semNil
  have h1 := congrArg G h.2.2
  rw [sndPair,majorNode4] at h1
  change majorM a=scanAccM n (majorM e) Z at h1
  have h' := semScanRun n a (nodeM 4 []) h.2.1 semNil
  have h2 := congrArg G h'.2.2
  rw [sndPair,majorNode4,h1] at h2
  exact ⟨h'.2.1,h2⟩

theorem takeWidthM (n w : M) (h : n≤ₚ width w) : width (takeM n w)=n := by
  rw [takeEM]
  have hw : width (scanAccM n w Z)=n := by rw [scanWidthM _ _ _ h,widthNil,addZ]
  rw [scanWidthM _ _ _ (by rw [hw];exact leR _),widthNil,addZ]

theorem maxLeftM (a b : M) : a≤ₚ maxM a b := by
  unfold maxM
  rw [condIf]
  split
  · exact leR _
  · rename_i h
    rcases leOrLt a b with h'|h'
    · exact h'
    · exact False.elim (h (leTrans (leStep _) h'))
theorem maxRightM (a b : M) : b≤ₚ maxM a b := by
  unfold maxM
  rw [condIf]
  split
  · assumption
  · exact leR _

theorem predWidthM (n : M) : n≤ₚ S (P n) := by
  by_cases h : n=Z
  · rw [h];exact leZ _
  · rw [pos h];exact leR _

#print axioms semEnvGetM
#print axioms semEnvTakeM
#print axioms takeWidthM
end
end FiniteTrace.LazyNumeric

