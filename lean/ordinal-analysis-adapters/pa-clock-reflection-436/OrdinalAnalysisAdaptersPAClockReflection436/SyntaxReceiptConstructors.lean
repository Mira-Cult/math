import PASigmaReceiptModel436.UniformConstructors

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge Aperture.PRA.Packed.BoundedGuard
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

def syntaxAtomM (l n:Bool)(t u e:M) := nodeM (lit (atomTag l n)) Z (atomRawM l n t u) e (pairN t u)

theorem admitAtomSyntax (l n:Bool)(t u e:M) (ht:Z<ₚ at1 termHeightPR t)(hu:Z<ₚ at1 termHeightPR u)
    : acceptedM (syntaxAtomM l n t u e) := by
  apply admitM _ (by rw [syntaxAtomM,nodeMode];exact modeSmall Z (.inl rfl))
  refine ⟨atomic (atomTag l n) l n,?_,?_⟩
  · cases l <;> cases n <;> simp [atomTag]
  · cases l <;> cases n <;>
      simp only [atomic,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,atom,neg,runPM,runIncM,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true,syntaxAtomM,nodeTag,nodePayload,runFM,runTM,
        fstPair,sndPair,nodeMode,nodeForm,nodeEnv,atomTag,atomRawM,atomTruth] at *
    all_goals exact ⟨ht,hu,.inl rfl⟩

def syntaxBinM (disj:Bool)(e a b:M) := nodeM (lit (if disj then 5 else 4)) Z (binRawM disj ⟦form I,a⟧ ⟦form I,b⟧) e (pairN a b)

theorem admitBinSyntax (disj:Bool)(e a b:M)(aa:acceptedM a)(ba:acceptedM b): acceptedM (syntaxBinM disj e a b) := by
  let r:=syntaxBinM disj e a b
  have knz : (lit (if disj then 5 else 4):M)≠Z := by intro z;have zz:=litInjective _ 0 z;cases disj <;> contradiction
  have pl : pairN a b<ₚ r:=payloadStrictM _ _ _ _ _ knz
  have al : a<ₚ r:=leTrans (leSucc (fstSmall a b)) pl
  have bl : b<ₚ r:=leTrans (leSucc (sndSmall a b)) pl
  apply admitM r (by change at1 (mode I) (syntaxBinM disj e a b)<ₚ lit 2;rw [syntaxBinM,nodeMode];exact modeSmall Z (.inl rfl))
  refine ⟨binary (if disj then 5 else 4) disj,?_,?_⟩
  · cases disj <;> simp
  · cases disj <;>
      simp only [binary,both,holdsM,unlessSyntax,runCM,runIM,runPM,runFM,runTM,truth,orE,andE,implies,neg,
        r,syntaxBinM,binRawM,mode,form,env,payload,tag,nodeM,fstPair,sndPair,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true] at *
    all_goals
      refine ⟨⟨al,aa⟩,⟨bl,ba⟩, .inl rfl⟩

def syntaxExM (x v e a:M) := nodeM (lit 6) Z (pairN (lit 4) (pairN (lit 5) (pairN x (pairN (lit 4) ⟦form I,a⟧)))) e (pairN x (pairN v a))

theorem admitExSyntax (x v e a:M)
    (aa:acceptedM a) : acceptedM (syntaxExM x v e a) := by
  let r:=syntaxExM x v e a
  have pl : pairN x (pairN v a)<ₚ r:=payloadStrictM _ _ _ _ _ (fun z=>by have z':6=0:=litInjective 6 0 z;contradiction)
  have al : a<ₚ r := leTrans (leSucc (leTrans (sndSmall v a) (sndSmall x (pairN v a)))) pl
  apply admitM r (by simp only [r,syntaxExM,nodeMode];exact modeSmall Z (.inl rfl))
  refine ⟨existential,by simp,?_⟩
  simp only [existential,both,holdsM,unlessSyntax,runCM,runIM,runFM,runTM,runPM,r,syntaxExM,mode,form,env,payload,tag,nodeM,
    fstPair,sndPair,existsE,forallE,neg,true_and,and_true]
  refine ⟨⟨by simpa only [r,syntaxExM,nodeM,form,runFM,runTM,runIM] using al,aa⟩,?_⟩
  exact .inl rfl

def syntaxAllM (x b a rows e:M) := nodeM (lit 7) Z (allRawM x b ⟦form I,a⟧) e (pairN x (pairN b (pairN a rows)))
theorem admitAllSyntax (x b a e rows:M)
    (ht:Z<ₚ at1 termHeightPR b)(fresh:at2 varPR b x=Z)(aa:acceptedM a): acceptedM (syntaxAllM x b a rows e) := by
  let r:=syntaxAllM x b a rows e
  let payloadM:=pairN x (pairN b (pairN a rows))
  have pl : payloadM<ₚ r:=payloadStrictM _ _ _ _ _ (fun z=>by have h:=litInjective 7 0 z;contradiction)
  have al : a<ₚ r:=leTrans (leSucc (leTrans (fstSmall a rows) (leTrans (sndSmall b _) (sndSmall x _)))) pl
  apply admitM r (by change at1 (mode I) (syntaxAllM x b a rows e)<ₚ lit 2;rw [syntaxAllM,nodeMode];exact modeSmall Z (.inl rfl))
  refine ⟨universal,by simp,?_⟩
  simp only [universal,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,boundedE,forallE,implies,atom,runPM,runFM,runTM,runLenM,
    r,syntaxAllM,allRawM,nodeM,mode,form,env,tag,payload,fstPair,sndPair,show (lit 0:M)=Z from rfl,true_and,and_true]
  refine ⟨ht,?_,⟨by simpa only [r,syntaxAllM,allRawM,nodeM,form,runFM,runTM,runIM] using al,aa⟩,.inl True.intro⟩
  · change at1 (two varPR _ _) _=lit 0
    rw [show (lit 0:M)=Z from rfl]
    unfold at1
    rw [twoE]
    change at2 varPR (at1 (F (T (T (T (T (T I)))))) _) (at1 (F (T (T (T (T I))))) _)=Z
    simpa only [runFM,runTM,runIM,fstPair,sndPair] using fresh

#print axioms admitAtomSyntax
#print axioms admitBinSyntax
#print axioms admitExSyntax
#print axioms admitAllSyntax
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
