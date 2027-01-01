import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaProofCourse

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR logicalAlphaRawPR logicalAlphaProofPR checkedPR

theorem logicalAlphaAtomAccepted (k : Nat) (a b o : M) (hk:k=0 ∨ k=1)
    (hv : at1 formHeightPR (pairN (lit k) (pairN a b))≠Z) :
    LogicalAlphaAccepted (pairN (lit k) (pairN a b)) o := by
  let v := pRow logicalAlphaProofStep (pairN (lit k) (pairN a b)) o
  have hp : VForm (eval (logicalOldForm pI) v) := by
    rw [logicalOldEval,canonFValid,show eval pI v=pairN (lit k) (pairN a b) from rowI _ _ _]
    exact hv
  have h := identityCodeValid (logicalOldForm pI) v hp
  rw [impEval,logicalOldEval,show eval pI v=pairN (lit k) (pairN a b) from rowI _ _ _,sndPair] at h
  unfold LogicalAlphaAccepted
  rw [logicalAlphaProofAtomEq _ _ _ _ hk,logicalAlphaAtom _ _ _ _ hk,logicalAlphaProofAtom,pairE,fstPair,sndPair]
  exact ⟨h,h⟩

theorem logicalAlphaImpAccepted (a b o : M)
    (ha : at1 formHeightPR a≠Z) (hb : at1 formHeightPR b≠Z)
    (ia : LogicalAlphaAccepted a o) (ib : LogicalAlphaAccepted b o) :
    LogicalAlphaAccepted (pairN (lit 3) (pairN a b)) o := by
  let v := pRow logicalAlphaProofStep (pairN (lit 3) (pairN a b)) o
  have la : eval pL v=a := rowPL _ _ _ _ _
  have rb : eval pR v=b := rowPR _ _ _ _ _
  have oo : eval pParam v=o := rowParam _ _ _
  have lp : eval (pLook pL) v=at2 logicalAlphaProofPR a o := by rw [logicalAlphaProofPR]; exact paramLookL logicalAlphaProofStep (lit 3) a b o (litNZ 3 (by decide))
  have rp : eval (pLook pR) v=at2 logicalAlphaProofPR b o := by rw [logicalAlphaProofPR]; exact paramLookR logicalAlphaProofStep (lit 3) a b o (litNZ 3 (by decide))
  let p := logicalOldForm pL
  let q := logicalOldForm pR
  let p' := logicalNewForm pL
  let q' := logicalNewForm pR
  have ep : eval p v=canonFN a := by unfold p; rw [logicalOldEval,la]
  have eq : eval q v=canonFN b := by unfold q; rw [logicalOldEval,rb]
  have ep' : eval p' v=canonFN (at2 logicalAlphaRawPR a o) := by unfold p'; rw [logicalNewEval,la,oo]
  have eq' : eval q' v=canonFN (at2 logicalAlphaRawPR b o) := by unfold q'; rw [logicalNewEval,rb,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact hb
  have hp' : VForm (eval p' v) := by rw [ep',canonFValid];exact logicalAlphaValidRaw o a ha
  have hq' : VForm (eval q' v) := by rw [eq',canonFValid];exact logicalAlphaValidRaw o b hb
  have af : VProof (eval (logicalForwardAt pL) v) (eval (mkImp p p') v) := by
    rw [logicalForwardAt,oneE,fE,lp,impEval,ep,ep',sndPair,sndPair];exact ia.1
  have ar : VProof (eval (logicalBackwardAt pL) v) (eval (mkImp p' p) v) := by
    rw [logicalBackwardAt,oneE,gE,lp,impEval,ep,ep',sndPair,sndPair];exact ia.2
  have bf : VProof (eval (logicalForwardAt pR) v) (eval (mkImp q q') v) := by
    rw [logicalForwardAt,oneE,fE,rp,impEval,eq,eq',sndPair,sndPair];exact ib.1
  have br : VProof (eval (logicalBackwardAt pR) v) (eval (mkImp q' q) v) := by
    rw [logicalBackwardAt,oneE,gE,rp,impEval,eq,eq',sndPair,sndPair];exact ib.2
  have h1 := impCongrValid p p' q q' _ _ v hp hp' hq hq' ar bf
  have h2 := impCongrValid p' p q' q _ _ v hp' hp hq' hq af br
  simp only [impEval,ep,ep',eq,eq',sndPair] at h1 h2
  unfold LogicalAlphaAccepted
  rw [logicalAlphaProofImpEq,logicalAlphaImp,logicalAlphaProofImp,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem logicalAlphaNegAccepted (a o : M) (ha : at1 formHeightPR a≠Z)
    (ia : LogicalAlphaAccepted a o) : LogicalAlphaAccepted (pairN (lit 4) a) o := by
  let v := pRow logicalAlphaProofStep (pairN (lit 4) a) o
  have la : eval pA v=a := rowPA logicalAlphaProofStep (lit 4) a o
  have oo : eval pParam v=o := rowParam _ _ _
  have lp : eval (pLook pA) v=at2 logicalAlphaProofPR a o := by rw [logicalAlphaProofPR]; exact paramLookA logicalAlphaProofStep (lit 4) a o (litNZ 4 (by decide))
  let p := logicalOldForm pA
  let q := logicalNewForm pA
  have ep : eval p v=canonFN a := by unfold p; rw [logicalOldEval,la]
  have eq : eval q v=canonFN (at2 logicalAlphaRawPR a o) := by unfold q; rw [logicalNewEval,la,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact logicalAlphaValidRaw o a ha
  have af : VProof (eval (logicalForwardAt pA) v) (eval (mkImp p q) v) := by
    rw [logicalForwardAt,oneE,fE,lp,impEval,ep,eq,sndPair,sndPair];exact ia.1
  have ar : VProof (eval (logicalBackwardAt pA) v) (eval (mkImp q p) v) := by
    rw [logicalBackwardAt,oneE,gE,lp,impEval,ep,eq,sndPair,sndPair];exact ia.2
  have h1 := negCongrValid q p _ v hq hp ar
  have h2 := negCongrValid p q _ v hp hq af
  simp only [impEval,negEval,ep,eq,sndPair] at h1 h2
  unfold LogicalAlphaAccepted
  rw [logicalAlphaProofNegEq,logicalAlphaNeg,logicalAlphaProofNeg,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem logicalAlphaAllAccepted (x a o : M) (ha : at1 formHeightPR a≠Z)
    (hx : x<ₚo) (ho : a<ₚo) (ia : LogicalAlphaAccepted a o) :
    LogicalAlphaAccepted (pairN (lit 5) (pairN x a)) o := by
  let n := pairN (lit 5) (pairN x a)
  let v := pRow logicalAlphaProofStep n o
  have la : eval pL v=x := rowPL _ _ _ _ _
  have rb : eval pR v=a := rowPR _ _ _ _ _
  have oo : eval pParam v=o := rowParam _ _ _
  have rp : eval (pLook pR) v=at2 logicalAlphaProofPR a o := by rw [logicalAlphaProofPR]; exact paramLookR logicalAlphaProofStep (lit 5) x a o (litNZ 5 (by decide))
  let y := o⊕ₚat1 logicalSizePR n
  have ey : eval logicalAlphaName v=y := logicalAlphaNameEval _ _ _
  have hn : at1 formHeightPR n≠Z := by unfold n; rw [formAll];exact (uPos _).mpr ha
  have hy : o<ₚy := nameAbove _ _ (logicalSizePositive n hn)
  have hxy : x≠y := ltNe (leTrans hx (leTrans (leStep _) hy))
  have hy' : o⊕ₚat1 logicalSizePR a<ₚy := by
    apply ltAddLeft
    unfold n; rw [logicalSizeAll]
    exact leR _
  let p := logicalOldForm pR
  let q := logicalNewForm pR
  have ep : eval p v=canonFN a := by unfold p; rw [logicalOldEval,rb]
  have eq : eval q v=canonFN (at2 logicalAlphaRawPR a o) := by unfold q; rw [logicalNewEval,rb,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact logicalAlphaValidRaw o a ha
  have af : VProof (eval (logicalForwardAt pR) v) (eval (mkImp p q) v) := by
    rw [logicalForwardAt,oneE,fE,rp,impEval,ep,eq,sndPair,sndPair];exact ia.1
  have ar : VProof (eval (logicalBackwardAt pR) v) (eval (mkImp q p) v) := by
    rw [logicalBackwardAt,oneE,gE,rp,impEval,ep,eq,sndPair,sndPair];exact ia.2
  have hf : at2 freePR (G (eval q v)) (eval logicalAlphaName v)=Z := by
    rw [eq,sndPair,ey]
    exact logicalAlphaFreeHigh o y (leTrans (leStep _) hy) a ho ha
  have hs : at2 safePR (G (eval q v)) (pairN (eval pL v) (G (eval (mkVar logicalAlphaName) v)))≠Z := by
    rw [eq,sndPair,rawVar,la,ey]
    change at2 safePR (at2 logicalAlphaRawPR a o) (pairN x (pairN Z y))≠Z
    rw [logicalAlphaSafeOutside o x y a ha (Or.inr hy')]
    exact Equations.nz _
  have ht : at2 safePR (G (eval q v)) (pairN (eval logicalAlphaName v) (G (eval (mkVar pL) v)))≠Z := by
    rw [eq,sndPair,rawVar,la,ey]
    change at2 safePR (at2 logicalAlphaRawPR a o) (pairN y (pairN Z x))≠Z
    rw [logicalAlphaSafeOutside o y x a ha (Or.inl (leTrans (leStep _) hx))]
    exact Equations.nz _
  obtain ⟨al,alr⟩ := alphaGuardedBoth pL logicalAlphaName q v hq hf hs (by rw [la,ey];exact hxy) ht
  have hvA := validAll pL p v hp
  have hvB := validAll pL q v hq
  have hvC := validAll logicalAlphaName (mkSubst q pL (mkVar logicalAlphaName)) v (validSubst q pL _ v hq (validVar _ v))
  have h1 := impChainValid _ _ _ _ _ v hvA hvB hvC (allLiftValid pL p q _ v hp hq af) al
  have h2 := impChainValid _ _ _ _ _ v hvC hvB hvA alr (allLiftValid pL q p _ v hq hp ar)
  simp only [impEval,allEval,rawSubst,rawVar,ep,eq,sndPair,la,ey] at h1 h2
  unfold LogicalAlphaAccepted
  rw [logicalAlphaProofAllEq,logicalAlphaAll,logicalAlphaProofAll,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem logicalAlphaAccepted (o : M) : ∀ n : M, n<ₚo → at1 formHeightPR n≠Z → LogicalAlphaAccepted n o := by
  refine strongQF (fun n : M=>n<ₚo → at1 formHeightPR n≠Z → LogicalAlphaAccepted n o)
    (by unfold LogicalAlphaAccepted VProof LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    exact logicalAlphaAtomAccepted 0 b c o (Or.inl rfl) hv
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd] at hv ⊢
    exact logicalAlphaAtomAccepted 1 b c o (Or.inr rfl) hv
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd]
    exact logicalAlphaImpAccepted b c o hvb hvc
      (ih b hb (leTrans hb (leTrans (leStep _) hn)) hvb) (ih c hc (leTrans hc (leTrans (leStep _) hn)) hvc)
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    have hva := (uPos _).mp hv
    rw [←hp,h4]
    exact logicalAlphaNegAccepted a o hva (ih a ha (leTrans ha (leTrans (leStep _) hn)) hva)
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbo : b<ₚo := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
    rw [←hp,h5,←hd,formAll] at hv
    have hvc := (uPos _).mp hv
    have hco := leTrans hc (leTrans (leStep _) hn)
    rw [←hp,h5,←hd]
    exact logicalAlphaAllAccepted b c o hvc hbo hco (ih c hc hco hvc)
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalAlphaAccepted
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
