import OrdinalAnalysisAdaptersPAClockReflection436.AllDistMacroContract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.AllDist
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def cont (p:M)(n:Nat)(s:M):M:=macroNodeM (lit n) (argA p) (argB p) (argC p) (base p) s
noncomputable def exit (p i a:M):M:=nodeM Z a (macroExpandM (principal p) (witness p i) i (endWord p)) Z

theorem advanceRead (p i:M)(n:Nat)(hn:n<6)(h:stage p=lit n):advance p i=match n with
    | 0=>pairN Z (cont p 1 Z) | 1=>pairN Z (cont p 2 Z) | 2=>pairN Z (cont p 3 i)
    | 3=>pairN Z (cont p 4 (saved p)) | 4=>pairN Z (cont p 5 (saved p))
    | _=>pairN O (exit p i (if i=Z then bim p else cim p)):=by
  unfold advance stepPR
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [stageBinaryAt p i 0 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 1 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 2 h _ _ rfl];unfold at2;rw [continueRead,constE];simp only [Equations.proj];rfl
  · rw [stageBinaryAt p i 3 h _ _ rfl];unfold at2;rw [continueRead,constE];simp only [oneE,Equations.proj];rfl
  · rw [stageBinaryAt p i 4 h _ _ rfl];unfold at2;rw [continueRead,constE];simp only [oneE,Equations.proj];rfl
  · rw [stageBinaryAt p i 5 h _ _ rfl];unfold at2;rw [exitRead,macroExpandRead,chooseE]
    simp only [oneE,Equations.proj]
    change pairN O (nodeM Z (cond i (at1 bi p) (at1 ci p)) (macroExpandM (principal p) (witness p i) i (endWord p)) Z)=pairN O (exit p i (if i=Z then bim p else cim p))
    rw [biRead,ciRead]
    by_cases hz:i=Z
    · rw [hz,condZ,ite_eq_left rfl];rfl
    · rw [condNZ hz,ite_eq_right hz];rfl

private theorem contFields (p:M)(m:Nat)(s:M):stage (cont p m s)=lit m∧argA (cont p m s)=argA p∧argB (cont p m s)=argB p∧argC (cont p m s)=argC p∧base (cont p m s)=base p∧saved (cont p m s)=s:=macroFields _ _ _ _ _ _
private theorem contRoot (p:M)(m:Nat)(s:M):root (cont p m s)=root p:=by obtain ⟨_,a,b,c,_,_⟩:=contFields p m s;unfold root Am Bm Cm;rw [a,b,c]
private theorem contWords (p:M)(m:Nat)(s:M):w1m (cont p m s)=w1m p∧w2m (cont p m s)=w2m p∧w3m (cont p m s)=quantExtend (rawPos (Cm p)) (w2m p) s:=by
  obtain ⟨_,a,b,c,w,e⟩:=contFields p m s
  simp only [w3m,w2m,w1m,Am,Bm,Cm,contRoot,a,b,c,w,e,and_self]
private theorem contSavedWords (p:M)(m:Nat):w4m (cont p m (saved p))=w4m p∧w5m (cont p m (saved p))=w5m p:=by
  obtain ⟨_,a,b,c,w,e⟩:=contFields p m (saved p)
  simp only [w5m,w4m,w3m,w2m,w1m,Am,Bm,Cm,contRoot,a,b,c,w,e,and_self]
private theorem contValid (p:M)(m:Nat)(s:M)(h:Valid p)(hm:m<6):Valid (cont p m s):=by
  obtain ⟨st,a,b,c,w,e⟩:=contFields p m s
  obtain ⟨_,r,hb,hc⟩:=(guardExact p).mp h
  apply (guardExact _).mpr;rw [st,b,c,w,contRoot]
  exact ⟨macroStageLt _ _ hm,r,hb,hc⟩
private theorem contRank (p:M)(n m:Nat)(s:M)(hs:stage p=lit n)(hnm:n<m)(hm:m≤6):count (cont p m s)<ₚcount p:=by rw [countRead,countRead,(contFields p m s).1,contRoot,hs];exact macroCountStep _ _ _ hnm hm
private theorem sizeB (p:M)(hb:at1 formHeightPR (argB p)≠Z):at1 logicalSizePR (bim p)≤ₚat1 logicalSizePR (root p):=by
  unfold bim instRaw;rw [logicalSizeSub _ _ _ hb]
  exact leTrans (sizeAllBody (argA p) (argB p)) (leTrans (sizeImpLeft (Bm p) (Cm p)) (sizeImpRight (Am p) (impN (Bm p) (Cm p))))
private theorem sizeC (p:M)(hc:at1 formHeightPR (argC p)≠Z):at1 logicalSizePR (cim p)≤ₚat1 logicalSizePR (root p):=by
  unfold cim instRaw;rw [logicalSizeSub _ _ _ hc]
  exact leTrans (sizeAllBody (argA p) (argC p)) (leTrans (sizeImpRight (Bm p) (Cm p)) (sizeImpRight (Am p) (impN (Bm p) (Cm p))))
private theorem exitRank (p i a:M)(n:Nat)(hn:n<6)(hs:stage p=lit n)(sz:at1 logicalSizePR a≤ₚat1 logicalSizePR (root p)):countM (exit p i a)<ₚcount p:=by
  unfold exit
  obtain ⟨ph,fo,_,_⟩:=nodeFields (Z:M) a (macroExpandM (principal p) (witness p i) i (endWord p)) Z
  rw [countExact,ph,ite_eq_left rfl,fo,countRead,hs]
  exact macroCountExit _ _ _ hn sz

theorem localRule (p i:M)(h:Valid p):MacroLocal Valid endWord count rule advance (principal p) (witness p i) p i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((guardExact p).mp h).1
  have mem:=principalMember p h;have hr:=ruleRead p i
  have hvb:=((guardExact p).mp h).2.2.1
  have hvc:=((guardExact p).mp h).2.2.2
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    have ee:endWord p=base p:=endRead p 0 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,root,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 1 Z) mem hr nz (advanceRead p i 0 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 0 1 Z hs (by decide) (by decide))
    have ew:endWord (cont p 1 Z)=w1m (cont p 1 Z):=endRead _ 1 (by decide) (contFields p 1 Z).1
    rw [ew,(contWords p 1 Z).1,pe,ee,root,expandDisj];rfl
  · have pe:principal p=rawPos (impN (Bm p) (Cm p)):=principalRead p 1 (by decide) hs
    have ee:endWord p=w1m p:=endRead p 1 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 2 Z) mem hr nz (advanceRead p i 1 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 1 2 Z hs (by decide) (by decide))
    have ew:endWord (cont p 2 Z)=w2m (cont p 2 Z):=endRead _ 2 (by decide) (contFields p 2 Z).1
    rw [ew,(contWords p 2 Z).2.1,pe,ee,expandDisj];rfl
  · have pe:principal p=rawPos (Cm p):=principalRead p 2 (by decide) hs
    have ee:endWord p=w2m p:=endRead p 2 (by decide) hs
    have wn:witness p i=i:=witnessRead p i 2 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,Cm,principalAllPos,pv,fstPair];exact fun e=>by have t:=litInjective 3 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 3 i) mem hr nz (advanceRead p i 2 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 2 3 i hs (by decide) (by decide))
    have ew:endWord (cont p 3 i)=w3m (cont p 3 i):=endRead _ 3 (by decide) (contFields p 3 i).1
    rw [ew,(contWords p 3 i).2.2,pe,ee,wn,Cm,expandAllPos]
  · have pe:principal p=rawNeg (Bm p):=principalRead p 3 (by decide) hs
    have ee:endWord p=w3m p:=endRead p 3 (by decide) hs
    have wn:witness p i=saved p:=witnessRead p i 3 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,Bm,principalAllNeg,pv,fstPair];exact fun e=>by have t:=litInjective 4 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 4 (saved p)) mem hr nz (advanceRead p i 3 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 3 4 (saved p) hs (by decide) (by decide))
    have ew:endWord (cont p 4 (saved p))=w4m (cont p 4 (saved p)):=endRead _ 4 (by decide) (contFields p 4 (saved p)).1
    rw [ew,(contSavedWords p 4).1,pe,ee,wn,Bm,expandAllNeg];rfl
  · have pe:principal p=rawNeg (Am p):=principalRead p 4 (by decide) hs
    have ee:endWord p=w4m p:=endRead p 4 (by decide) hs
    have wn:witness p i=saved p:=witnessRead p i 4 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,Am,principalAllNeg,pv,fstPair];exact fun e=>by have t:=litInjective 4 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 5 (saved p)) mem hr nz (advanceRead p i 4 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 4 5 (saved p) hs (by decide) (by decide))
    have ew:endWord (cont p 5 (saved p))=w5m (cont p 5 (saved p)):=endRead _ 5 (by decide) (contFields p 5 (saved p)).1
    rw [ew,(contSavedWords p 5).2,pe,ee,wn,Am,expandAllNeg];rfl
  · have pe:principal p=rawNeg (impN (bim p) (cim p)):=principalRead p 5 (by decide) hs
    have ee:endWord p=w5m p:=endRead p 5 (by decide) hs
    have nz:F (principalM (principal p) (witness p i))≠Z:=by rw [pe,principalImpNeg,pv,fstPair];exact Equations.nz _
    have exp:macroExpandM (principal p) (witness p i) i (endWord p)=conjExtend (impN (bim p) (cim p)) (w5m p) i:=by rw [pe,ee,expandConj]
    have ar:advance p i=pairN O (exit p i (if i=Z then bim p else cim p)):=advanceRead p i 5 (by decide) hs
    by_cases hi:i=Z
    · rw [ite_eq_left hi] at ar
      let q:=exit p i (bim p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,conjExtendImp,ite_eq_left hi]
        apply prefixIdentityValid _ _ (principalAllBranchValid _ _ _ hvb)
        · exact memberHead _ _
        · unfold w5m Am w4m Bm;rw [quantExtendNeg,quantExtendNeg];exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
      exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 5 (by decide) hs (sizeB p hvb))
    · rw [ite_eq_right hi] at ar
      let q:=exit p i (cim p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [exp,conjExtendImp,ite_eq_right hi]
        apply prefixIdentityValid _ _ (principalAllBranchValid _ _ _ hvc)
        · unfold w5m Am w4m Bm w3m Cm;rw [quantExtendNeg,quantExtendNeg,quantExtendPos];exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
        · exact memberHead _ _
      exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 5 (by decide) hs (sizeC p hvc))
#print axioms localRule
end PALogic.Spec.PA.Signed.MacroPrefix.AllDist
