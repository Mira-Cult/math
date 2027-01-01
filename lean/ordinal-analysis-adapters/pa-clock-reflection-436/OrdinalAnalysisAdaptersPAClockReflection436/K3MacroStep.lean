import OrdinalAnalysisAdaptersPAClockReflection436.K3MacroContract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.K3
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def cont (p:M)(n:Nat)(s:M):M:=macroNodeM (lit n) (argA p) (argB p) (argC p) (base p) s
noncomputable def exit (p i a:M):M:=nodeM Z a (macroExpandM (principal p) Z i (endWord p)) Z

theorem advanceRead (p i:M)(n:Nat)(hn:n<4)(h:stage p=lit n):advance p i=match n with
    | 0=>pairN Z (cont p 1 Z) | 1=>pairN Z (cont p 2 Z) | 2=>pairN Z (cont p 3 i)
    | _=>pairN O (exit p i (if saved p=Z then argB p else argA p)):=by
  unfold advance stepPR
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · rw [stageBinaryAt p i 0 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 1 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 2 h _ _ rfl];unfold at2;rw [continueRead,constE];simp only [Equations.proj];rfl
  · rw [stageBinaryAt p i 3 h _ _ rfl];unfold at2;rw [exitRead,macroExpandRead,chooseE]
    simp only [oneE,Equations.proj,Equations.zero]
    change pairN O (nodeM Z (cond (saved p) (argB p) (argA p)) (macroExpandM (principal p) Z i (endWord p)) Z)=pairN O (exit p i (if saved p=Z then argB p else argA p))
    by_cases hs:saved p=Z
    · rw [hs,condZ,ite_eq_left rfl];rfl
    · rw [condNZ hs,ite_eq_right hs];rfl

private theorem contFields (p:M)(m:Nat)(s:M):stage (cont p m s)=lit m∧argA (cont p m s)=argA p∧argB (cont p m s)=argB p∧argC (cont p m s)=argC p∧base (cont p m s)=base p∧saved (cont p m s)=s:=macroFields _ _ _ _ _ _
private theorem contRoot (p:M)(m:Nat)(s:M):root (cont p m s)=root p:=by obtain ⟨_,a,b,_,_,_⟩:=contFields p m s;unfold root Am Bm;rw [a,b]
private theorem contWords (p:M)(m:Nat)(s:M):w1m (cont p m s)=w1m p∧w2m (cont p m s)=w2m p∧w3m (cont p m s)=conjExtend (Am p) (w2m p) s:=by
  obtain ⟨_,a,b,_,w,e⟩:=contFields p m s
  simp only [w3m,w2m,w1m,Am,Bm,contRoot,a,b,w,e,and_self]
private theorem contValid (p:M)(m:Nat)(s:M)(h:Valid p)(hm:m<4):Valid (cont p m s):=by
  obtain ⟨st,a,b,c,w,e⟩:=contFields p m s
  obtain ⟨_,r,ha,hb⟩:=(guardExact p).mp h
  apply (guardExact _).mpr;rw [st,a,b,w,contRoot]
  exact ⟨macroStageLt _ _ hm,r,ha,hb⟩
private theorem contRank (p:M)(n m:Nat)(s:M)(hs:stage p=lit n)(hnm:n<m)(hm:m≤6):count (cont p m s)<ₚcount p:=by rw [countRead,countRead,(contFields p m s).1,contRoot,hs];exact macroCountStep _ _ _ hnm hm
private theorem sizeA (p:M):at1 logicalSizePR (argA p)≤ₚat1 logicalSizePR (root p):=leTrans (sizeImpLeft (argA p) (argB p)) (sizeImpRight (Am p) (Bm p))
private theorem sizeB (p:M):at1 logicalSizePR (argB p)≤ₚat1 logicalSizePR (root p):=leTrans (sizeImpRight (argA p) (argB p)) (sizeImpRight (Am p) (Bm p))
private theorem exitRank (p i a:M)(n:Nat)(hn:n<6)(hs:stage p=lit n)(sz:at1 logicalSizePR a≤ₚat1 logicalSizePR (root p)):countM (exit p i a)<ₚcount p:=by
  unfold exit
  obtain ⟨ph,fo,_,_⟩:=nodeFields (Z:M) a (macroExpandM (principal p) Z i (endWord p)) Z
  rw [countExact,ph,ite_eq_left rfl,fo,countRead,hs]
  exact macroCountExit _ _ _ hn sz

theorem localRule (p i:M)(h:Valid p):MacroLocal Valid endWord count rule advance (principal p) Z p i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((guardExact p).mp h).1
  have mem:=principalMember p h;have hr:=ruleRead p i
  have hva:=((guardExact p).mp h).2.2.1
  have hvb:=((guardExact p).mp h).2.2.2
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    have ee:endWord p=base p:=endRead p 0 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,root,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 1 Z) mem hr nz (advanceRead p i 0 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 0 1 Z hs (by decide) (by decide))
    have ew:endWord (cont p 1 Z)=w1m (cont p 1 Z):=endRead _ 1 (by decide) (contFields p 1 Z).1
    rw [ew,(contWords p 1 Z).1,pe,ee,root,expandDisj];rfl
  · have pe:principal p=rawPos (Bm p):=principalRead p 1 (by decide) hs
    have ee:endWord p=w1m p:=endRead p 1 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,Bm,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 2 Z) mem hr nz (advanceRead p i 1 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 1 2 Z hs (by decide) (by decide))
    have ew:endWord (cont p 2 Z)=w2m (cont p 2 Z):=endRead _ 2 (by decide) (contFields p 2 Z).1
    rw [ew,(contWords p 2 Z).2.1,pe,ee,Bm,expandDisj];rfl
  · have pe:principal p=rawNeg (Am p):=principalRead p 2 (by decide) hs
    have ee:endWord p=w2m p:=endRead p 2 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by rw [pe,Am,principalImpNeg,pv,fstPair];exact Equations.nz _
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p 3 i) mem hr nz (advanceRead p i 2 (by decide) hs) (contValid _ _ _ h (by decide)) _ (contRank p 2 3 i hs (by decide) (by decide))
    have ew:endWord (cont p 3 i)=w3m (cont p 3 i):=endRead _ 3 (by decide) (contFields p 3 i).1
    rw [ew,(contWords p 3 i).2.2,pe,ee,Am,expandConj]
  · have pe:principal p=lastPrincipal p:=principalRead p 3 (by decide) hs
    have ee:endWord p=w3m p:=endRead p 3 (by decide) hs
    have ar:advance p i=pairN O (exit p i (if saved p=Z then argB p else argA p)):=advanceRead p i 3 (by decide) hs
    have nz:F (principalM (principal p) Z)≠Z:=by
      rw [pe,lastPrincipal]
      split
      · rw [principalNegPos,pv,fstPair];exact fun e=>by have a:=litInjective 5 0 e;contradiction
      · rw [principalNegNeg,pv,fstPair];exact fun e=>by have a:=litInjective 5 0 e;contradiction
    by_cases hz:saved p=Z
    · rw [ite_eq_left hz] at ar
      let q:=exit p i (argB p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [pe,lastPrincipal,ite_eq_left hz,ee,expandNegPos,negExtendPos]
        apply prefixIdentityValid _ _ hvb
        · unfold w3m Am w2m Bm;rw [conjExtendImp,ite_eq_left hz,disjExtendImp]
          exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
        · exact memberHead _ _
      exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 3 (by decide) hs (sizeB p))
    · rw [ite_eq_right hz] at ar
      let q:=exit p i (argA p)
      have qh:identityAdmitted q:=by
        unfold q exit;rw [pe,lastPrincipal,ite_eq_right hz,ee,expandNegNeg,negExtendNeg]
        apply prefixIdentityValid _ _ hva
        · exact memberHead _ _
        · unfold w3m Am w2m Bm;rw [conjExtendImp,ite_eq_right hz,disjExtendImp]
          exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
      exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz ar qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i _ 3 (by decide) hs (sizeA p))
#print axioms localRule
end PALogic.Spec.PA.Signed.MacroPrefix.K3
