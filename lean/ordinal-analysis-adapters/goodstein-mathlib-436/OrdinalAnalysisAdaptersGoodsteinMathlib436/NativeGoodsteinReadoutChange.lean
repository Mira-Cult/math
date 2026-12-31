import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinChangeOrder

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem prefixAtSmallPower (b n k:M)(large:O<ₚb)(small:n<ₚpowerM k b):
    prefixM b n k=readoutM b n:=by
  rcases leOrLt n k with le|lt
  · exact prefixStable _ _ _ large le
  · have all:∀ i:M,k≤ₚi→prefixM b n i=prefixM b n k:=by
      intro i
      refine Model.induction (fun i=>k≤ₚi→prefixM b n i=prefixM b n k)
        (by unfold prefixM foldDigitM tableM LEq;pra_matrix) ?_ ?_ i
      · intro h;unfold LEq at h;rw [subZ] at h;rw [h]
      · intro i ih bound
        rcases leOrLt k i with l|g
        · have sl:n<ₚpowerM i b:=leTrans small (powerMono b k i large l)
          rw [prefixSucc _ _ _ large,digitEq,quotientSmall _ _ sl,remZero,repeatZero,ih l]
        · rcases ltOrEq bound with lt|eq
          · exact False.elim (notLT _ (leTrans lt g))
          · rw [eq]
    exact (all n (leTrans (leStep _) lt)).symm.trans (prefixStable b n n large (leR _))

theorem prefixEqualRemainder (b n m k:M)(large:O<ₚb)
    (eq:remM n (powerM k b)=remM m (powerM k b)):
    prefixM b n k=prefixM b m k:=by
  have h:=prefixLess b n m k large (fun i _ j l=>readoutIncreasing b j i large l)
  have g:=prefixLess b m n k large (fun i _ j l=>readoutIncreasing b j i large l)
  by_contra ne
  have po:=pairOrderM (prefixM b n k) (prefixM b m k)
  rw [PairOrder,ite_eq_right ne] at po
  rcases po with p|p
  · have bad:=h.mp p.1;rw [eq] at bad;exact notLT _ bad
  · have bad:=g.mp p.2;rw [eq] at bad;exact notLT _ bad

theorem readoutAppendDigit (b e d r:M)(large:O<ₚb)(dlt:d<ₚb)(rlt:r<ₚpowerM e b):
    readoutM b (r⊕ₚtimesM d (powerM e b))=
      repeatM d (readoutM b e) (readoutM b r):=by
  let p:=powerM e b
  let y:=r⊕ₚtimesM d p
  have bn:b≠Z:=fun e=>noSuccZ _ (e ▸ large)
  have pn:p≠Z:=powerPositive b e bn
  have eq:timesM d p⊕ₚr=y:=addComm _ _
  have qr:quotM y p=d:=quotientUnique y p d r pn rlt eq
  have rr:remM y p=r:=remainderUnique y p d r pn rlt eq
  have dr:digitM b y e=d:=by rw [digitEq,qr,remainderSmall d b dlt]
  have yt:y<ₚpowerM (S e) b:=by
    rw [powerSucc,mulMComm p b,←eq]
    have h:S (timesM d p⊕ₚr)≤ₚtimesM (S d) p:=by
      rw [timesMSucc,←addS];exact leAddLeft _ rlt
    exact leTrans h (mulMLe _ _ _ dlt)
  have rr2:remM r p=r:=remainderSmall r p rlt
  have pe:=prefixEqualRemainder b y r e large (rr.trans rr2.symm)
  have pe2:=prefixAtSmallPower b r e large rlt
  change readoutM b y=_
  rw [←prefixAtSmallPower _ _ _ large yt,prefixSucc _ _ _ large,dr,pe,pe2]

def readoutChangeCheck : PR 2 :=
  let b:=one first (.proj 1)
  let c:=one second (.proj 1)
  let n:=.proj 0
  eqIf (two readoutProgram (two changeProgram n (.proj 1)) c)
    (two readoutProgram n b) (constant 1) .zero

theorem readoutChangeCheckIff (n b c:M):
    at2 readoutChangeCheck n (pairN b c)=O↔readoutM c (changeM n (pairN b c))=readoutM b n:=by
  unfold at2 readoutChangeCheck
  rw [eqIfE',twoE,twoE,twoE,oneE,oneE]
  simp only [Equations.proj,constE,Equations.zero]
  change (if readoutM (G (pairN b c)) (changeM n (pairN b c))=readoutM (F (pairN b c)) n then O else Z)=O↔_
  rw [fstPair,sndPair]
  by_cases h:readoutM c (changeM n (pairN b c))=readoutM b n
  · simp [h]
  · simp [h,show (Z:M)≠O from fun z=>Equations.nz _ z.symm]

theorem readoutChange (b c n:M)(large:O<ₚb)(bc:b≤ₚc):
    readoutM c (changeM n (pairN b c))=readoutM b n:=by
  have cn:O<ₚc:=leTrans large bc
  have bn:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  have all:∀ x:M,at2 readoutChangeCheck x (pairN b c)=O:=by
    apply strongBool readoutChangeCheck (pairN b c)
    intro x ih
    apply (readoutChangeCheckIff x b c).mpr
    rw [←changePrefixStable _ _ _ _ large (leR x),←prefixStable b x x large (leR _)]
    have p:∀ k:M,k≤ₚx → readoutM c (changePrefix b c x k)=prefixM b x k:=by
      intro k
      refine Model.induction (fun i=>i≤ₚx → readoutM c (changePrefix b c x i)=prefixM b x i)
        (by unfold readoutM changePrefix sumM prefixM foldDigitM tableM LEq;pra_matrix) ?_ ?_ k
      · intro _
        rw [changePrefixZero,prefixZero,readoutEqModel,foldDigitZero]
      · intro i hi bound
        have sl:=changePrefixBound b c x i large bc (fun j _ l lt=>changeIncreasing b c l j large bc lt)
        have dl:=leTrans (digitBound b x i bn) bc
        rw [changePrefixSucc _ _ _ _ large,readoutAppendDigit _ _ _ _ cn dl sl,
          hi (leTrans (leStep _) bound),prefixSucc _ _ _ large,(readoutChangeCheckIff i b c).mp (ih i bound)]
    exact p x (leR _)
  exact (readoutChangeCheckIff n b c).mp (all n)

theorem changeZero (b c:M):changeM Z (pairN b c)=Z:=by rw [changeEq,sumZero]

theorem runMarkerValid (n i:M):validM (markerM n i)=O:=by
  rw [markerEq]
  apply readoutValid
  exact leTrans (leSucc (leSucc (leZ n))) (leParts _ _)

theorem runMarkerDescent (n i:M)(nz:runM n i≠Z):
    lessM (markerM n (S i)) (markerM n i)=O:=by
  let b:=S (S n)⊕ₚ i
  let v:=runM n i
  have large:O<ₚb:=leTrans (leSucc (leSucc (leZ n))) (leParts _ _)
  have bc:b≤ₚ S b:=leStep _
  have lz:Z<ₚv:=by have vn:v≠Z:=nz;rw [←pos vn];exact leSucc (leZ _)
  have ch:=changeIncreasing b (S b) Z v large bc lz
  rw [changeZero] at ch
  have chnz:changeM v (pairN b (S b))≠Z:=fun z=>noSuccZ _ (z ▸ ch)
  have p:P (changeM v (pairN b (S b)))<ₚchangeM v (pairN b (S b)):=by
    show S (P (changeM v (pairN b (S b))))≤ₚchangeM v (pairN b (S b))
    rw [pos chnz];exact leR _
  rw [markerEq,markerEq,runSucc,addS]
  change lessM (readoutM (S b) (P (changeM v (pairN b (S b))))) (readoutM b v)=O
  rw [←readoutChange b (S b) v large bc]
  exact readoutIncreasing (S b) _ _ (leTrans large bc) p

#print axioms readoutChange
#print axioms runMarkerValid
#print axioms runMarkerDescent
end OrdinalProperties.Goodstein.Model
