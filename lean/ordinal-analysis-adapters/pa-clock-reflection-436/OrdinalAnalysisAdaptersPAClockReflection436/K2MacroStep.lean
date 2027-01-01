import OrdinalAnalysisAdaptersPAClockReflection436.K2MacroContract
import OrdinalAnalysisAdaptersPAClockReflection436.MacroExpandLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.K2
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Model continuation and exit exactly match the PR stage dispatcher. -/
def cont (p:M)(n:Nat):M:=macroNodeM (lit n) (argA p) (argB p) (argC p) (base p) Z
noncomputable def exit (p i a:M):M:=nodeM Z a (macroExpandM (principal p) Z i (endWord p)) Z

theorem advanceRead (p i:M)(n:Nat)(hn:n<6)(h:stage p=lit n):advance p i=match n with
    | 0=>pairN Z (cont p 1) | 1=>pairN Z (cont p 2) | 2=>pairN Z (cont p 3)
    | 3=>if i=Z then pairN O (exit p i (argA p)) else pairN Z (cont p 4)
    | 4=>if i=Z then pairN Z (cont p 5) else pairN O (exit p i (argC p))
    | _=>pairN O (exit p i (if i=Z then argA p else argB p)):=by
  unfold advance stepPR
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [stageBinaryAt p i 0 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 1 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 2 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 3 h _ _ rfl];unfold at2;change _ = (if i=Z then pairN O (exit p i (argA p)) else pairN Z (cont p 4));rw [chooseE,Equations.proj];change cond i _ _ = _
    by_cases hi:i=Z
    · rw [hi,condZ,ite_eq_left rfl,exitRead,macroExpandRead];simp only [oneE,Equations.proj,Equations.zero];rfl
    · rw [condNZ hi,ite_eq_right hi,continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 4 h _ _ rfl];unfold at2;change _ = (if i=Z then pairN Z (cont p 5) else pairN O (exit p i (argC p)));rw [chooseE,Equations.proj];change cond i _ _ = _
    by_cases hi:i=Z
    · rw [hi,condZ,ite_eq_left rfl,continueRead,Equations.proj,constE,Equations.zero];rfl
    · rw [condNZ hi,ite_eq_right hi,exitRead,macroExpandRead];simp only [oneE,Equations.proj,Equations.zero];rfl
  · rw [stageBinaryAt p i 5 h _ _ rfl];unfold at2;change _ = (pairN O (exit p i (if i=Z then argA p else argB p)));rw [chooseE,Equations.proj];change cond i _ _ = _
    by_cases hi:i=Z
    · rw [hi,condZ,ite_eq_left rfl,exitRead,macroExpandRead];simp only [oneE,Equations.proj,Equations.zero];rfl
    · rw [condNZ hi,ite_eq_right hi,exitRead,macroExpandRead];simp only [oneE,Equations.proj,Equations.zero];rfl

private theorem contFields (p:M)(m:Nat):stage (cont p m)=lit m∧argA (cont p m)=argA p∧argB (cont p m)=argB p∧argC (cont p m)=argC p∧base (cont p m)=base p∧saved (cont p m)=Z:=macroFields _ _ _ _ _ _
private theorem contRoot (p:M)(m:Nat):root (cont p m)=root p:=by
  obtain ⟨_,a,b,c,_,_⟩:=contFields p m;unfold root Am Bm Cm;rw [a,b,c]
private theorem contWords (p:M)(m:Nat):w1m (cont p m)=w1m p∧w2m (cont p m)=w2m p∧w3m (cont p m)=w3m p∧w4m (cont p m)=w4m p∧w5m (cont p m)=w5m p:=by
  obtain ⟨_,a,b,c,w,_⟩:=contFields p m
  simp only [w5m,w4m,w3m,w2m,w1m,Am,Bm,Cm,contRoot,a,b,c,w,and_self]
private theorem contValid (p:M)(m:Nat)(h:Valid p)(hm:m<6):Valid (cont p m):=by
  obtain ⟨s,a,b,c,w,_⟩:=contFields p m
  obtain ⟨_,rootM,ha,hb,hc⟩:=(guardExact p).mp h
  apply (guardExact _).mpr;rw [s,a,b,c,w,contRoot]
  have le:(lit (m+1):M)≤ₚlit 6:=macroStageLt _ _ hm
  exact ⟨le,rootM,ha,hb,hc⟩
private theorem contRank (p:M)(n m:Nat)(hs:stage p=lit n)(hnm:n<m)(hm:m≤6):count (cont p m)<ₚcount p:=by
  rw [countRead,countRead,(contFields p m).1,contRoot,hs];exact macroCountStep _ _ _ hnm hm

private theorem sizeA (p:M):at1 logicalSizePR (argA p)≤ₚat1 logicalSizePR (root p):=leTrans (sizeImpLeft _ _) (sizeImpLeft _ _)
private theorem sizeB (p:M):at1 logicalSizePR (argB p)≤ₚat1 logicalSizePR (root p):=leTrans (sizeImpRight (argA p) (argB p)) (leTrans (sizeImpLeft (Bm p) (Cm p)) (sizeImpRight (Am p) (impN (Bm p) (Cm p))))
private theorem sizeC (p:M):at1 logicalSizePR (argC p)≤ₚat1 logicalSizePR (root p):=leTrans (sizeImpRight (argA p) (argC p)) (leTrans (sizeImpRight (Bm p) (Cm p)) (sizeImpRight (Am p) (impN (Bm p) (Cm p))))

private theorem exitRank (p i a:M)(n:Nat)(hn:n<6)(hs:stage p=lit n)(sz:at1 logicalSizePR a≤ₚat1 logicalSizePR (root p)):
    countM (exit p i a)<ₚcount p:=by
  unfold exit
  obtain ⟨ph,fo,_,_⟩:=nodeFields (Z:M) a (macroExpandM (principal p) Z i (endWord p)) Z
  rw [countExact,ph,ite_eq_left rfl,fo,countRead,hs]
  exact macroCountExit _ _ _ hn sz

/-- Actual K2 finite macro local contract in every admitted source
state. No caller supplies a principal or transition formula. -/
theorem localRule (p i:M)(h:Valid p):MacroLocal Valid endWord count rule advance (principal p) Z p i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((guardExact p).mp h).1
  have mem:=principalMember p h;have hr:=ruleRead p i
  have hva:at1 formHeightPR (argA p)≠Z:=((guardExact p).mp h).2.2.1
  have hvb:at1 formHeightPR (argB p)≠Z:=((guardExact p).mp h).2.2.2.1
  have hvc:at1 formHeightPR (argC p)≠Z:=((guardExact p).mp h).2.2.2.2
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    have ee:endWord p=base p:=endRead p 0 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,root,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 1) mem hr nz (advanceRead p i 0 (by decide) hs) (contValid _ _ h (by decide)) _ (contRank p 0 1 hs (by decide) (by decide))
    have ew:endWord (cont p 1)=w1m (cont p 1):=endRead _ 1 (by decide) (contFields p 1).1
    rw [ew,(contWords p 1).1,pe,ee,root,expandDisj];rfl
  · have pe:principal p=rawPos (impN (Bm p) (Cm p)):=principalRead p 1 (by decide) hs;have ee:endWord p=w1m p:=endRead p 1 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 2) mem hr nz (advanceRead p i 1 (by decide) hs) (contValid _ _ h (by decide)) _ (contRank p 1 2 hs (by decide) (by decide))
    have ew:endWord (cont p 2)=w2m (cont p 2):=endRead _ 2 (by decide) (contFields p 2).1
    rw [ew,(contWords p 2).2.1,pe,ee,expandDisj];rfl
  · have pe:principal p=rawPos (Cm p):=principalRead p 2 (by decide) hs;have ee:endWord p=w2m p:=endRead p 2 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,Cm,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 3) mem hr nz (advanceRead p i 2 (by decide) hs) (contValid _ _ h (by decide)) _ (contRank p 2 3 hs (by decide) (by decide))
    have ew:endWord (cont p 3)=w3m (cont p 3):=endRead _ 3 (by decide) (contFields p 3).1
    rw [ew,(contWords p 3).2.2.1,pe,ee,Cm,expandDisj];rfl
  · have pe:principal p=rawNeg (Am p):=principalRead p 3 (by decide) hs;have ee:endWord p=w3m p:=endRead p 3 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,Am,principalImpNeg,pv,fstPair];exact Equations.nz _
    have exp:macroExpandM (principal p) Z i (endWord p)=conjExtend (Am p) (w3m p) i:=by rw [pe,ee,Am,expandConj]
    have ar:advance p i=(if i=Z then pairN O (exit p i (argA p)) else pairN Z (cont p 4)):=advanceRead p i 3 (by decide) hs
    by_cases hi:i=Z
    · rw [ite_eq_left hi] at ar
      let q:=exit p i (argA p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,Am,conjExtendImp,ite_eq_left hi]
        apply prefixIdentityValid _ _ hva
        · exact memberHead _ _
        · unfold w3m Cm;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
      apply macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 3 (by decide) hs (sizeA p))
    · rw [ite_eq_right hi] at ar
      apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 4) mem hr nz ar (contValid _ _ h (by decide)) _ (contRank p 3 4 hs (by decide) (by decide))
      have ew:endWord (cont p 4)=w4m (cont p 4):=endRead _ 4 (by decide) (contFields p 4).1
      rw [ew,(contWords p 4).2.2.2.1,exp,w4m,Am,conjExtendImp,conjExtendImp,ite_eq_right hi,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  · have pe:principal p=rawNeg (impN (argB p) (argC p)):=principalRead p 4 (by decide) hs;have ee:endWord p=w4m p:=endRead p 4 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,principalImpNeg,pv,fstPair];exact Equations.nz _
    have exp:macroExpandM (principal p) Z i (endWord p)=conjExtend (impN (argB p) (argC p)) (w4m p) i:=by rw [pe,ee,expandConj]
    have ar:advance p i=(if i=Z then pairN Z (cont p 5) else pairN O (exit p i (argC p))):=advanceRead p i 4 (by decide) hs
    by_cases hi:i=Z
    · rw [ite_eq_left hi] at ar
      apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 5) mem hr nz ar (contValid _ _ h (by decide)) _ (contRank p 4 5 hs (by decide) (by decide))
      have ew:endWord (cont p 5)=w5m (cont p 5):=endRead _ 5 (by decide) (contFields p 5).1
      rw [ew,(contWords p 5).2.2.2.2,exp,w5m,hi]
    · rw [ite_eq_right hi] at ar
      let q:=exit p i (argC p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,conjExtendImp,ite_eq_right hi]
        apply prefixIdentityValid _ _ hvc
        · unfold w4m Am;rw [conjExtendImp,ite_eq_right (show (O:M)≠Z from Equations.nz _)];unfold w3m Cm;rw [disjExtendImp]
          exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
        · exact memberHead _ _
      apply macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 4 (by decide) hs (sizeC p))
  · have pe:principal p=rawNeg (Bm p):=principalRead p 5 (by decide) hs;have ee:endWord p=w5m p:=endRead p 5 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,Bm,principalImpNeg,pv,fstPair];exact Equations.nz _
    have exp:macroExpandM (principal p) Z i (endWord p)=conjExtend (Bm p) (w5m p) i:=by rw [pe,ee,Bm,expandConj]
    have ar:advance p i=(pairN O (exit p i (if i=Z then argA p else argB p))):=advanceRead p i 5 (by decide) hs
    by_cases hi:i=Z
    · rw [ite_eq_left hi] at ar
      let q:=exit p i (argA p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,Bm,conjExtendImp,ite_eq_left hi]
        apply prefixIdentityValid _ _ hva
        · exact memberHead _ _
        · unfold w5m;rw [conjExtendImp,ite_eq_left rfl];unfold w4m Am;rw [conjExtendImp,ite_eq_right (show (O:M)≠Z from Equations.nz _)];unfold w3m Cm;rw [disjExtendImp]
          exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
      apply macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 5 (by decide) hs (sizeA p))
    · rw [ite_eq_right hi] at ar
      let q:=exit p i (argB p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,Bm,conjExtendImp,ite_eq_right hi]
        apply prefixIdentityValid _ _ hvb
        · unfold w5m;rw [conjExtendImp,ite_eq_left rfl];exact memberTail _ _ _ (memberHead _ _)
        · exact memberHead _ _
      apply macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 5 (by decide) hs (sizeB p))
#print axioms advanceRead
#print axioms localRule
end PALogic.Spec.PA.Signed.MacroPrefix.K2
