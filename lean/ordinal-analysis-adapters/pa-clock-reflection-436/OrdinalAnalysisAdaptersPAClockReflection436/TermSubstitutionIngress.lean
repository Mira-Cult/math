import OrdinalAnalysisAdaptersPAClockReflection436.PairedMateTerminal
import OrdinalAnalysisAdaptersPAClockReflection436.ClosedTermValue
import OrdinalAnalysisAdaptersPAClockReflection436.TermSubstitutionRead
import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR termSubPR formHeightPR termHeightPR termEvalPR principalPR

/-- Exact finite prefix for the original universal-elimination axiom
with a closed (but not necessarily numeral) raw term. Its numerical
value is used as the existential reply in the negative universal;
the actual original substituted term stays in the positive code. -/
def allElimPrefixCore (x p t w e:PR k):PR k:=
  let A:=all x p
  let P:=subst p x t
  let n:=two termEvalPR t e
  let Q:=instNumeralRawCode x p n
  let w0:=two disjExtendPR (imp A P) w
  let w1:=three quantExtendPR (negativePR A) w0 n
  pairNode .zero P Q w1 .zero

def allElimMateCore (x p t e:PR k):PR k:=mateNode p x t (one numeralRaw (two termEvalPR t e))

theorem allElimPrefixCoreMate (x p t w e:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(ht:at1 termHeightPR (eval t v)≠Z)
    (hc:∀i:M,at2 varPR (eval t v) i=Z):
    (mateDecode (eval (allElimMateCore x p t e) v)).Realizes (eval (allElimPrefixCore x p t w e) v):=by
  let X:=eval x v;let P:=eval p v;let T:=eval t v;let n:=at2 termEvalPR T (eval e v)
  let mate:MateData M:=⟨P,X,T,at1 numeralRaw n⟩
  have valid:mate.Valid:=by
    refine ⟨hp,ht,?_,hc,numeralNoVar n,?_⟩
    · rw [numeralHeight];exact Equations.nz _
    · intro z;rw [evalNumeralRaw];exact termEvalClosed T z (eval e v) ht hc
  have hm:mateDecode (eval (allElimMateCore x p t e) v)=mate:=by unfold allElimMateCore;rw [mateNodeRead,oneE,twoE,mateDecodeEncode]
  rw [hm]
  unfold allElimPrefixCore
  simp only [pairNodeExact,Equations.zero,subst,twoE,threeEActual,pairE,imp,all,binModel,taggedModel,constE,negativePR,instNumeralRawRead]
  change mate.Realizes (pairNodeM Z mate.pos mate.neg (quantExtend (rawNeg (allN X P)) (disjExtend (impN (allN X P) mate.pos) (eval w v)) n) Z)
  apply mateStart mate valid
  · rw [quantExtendNeg,disjExtendImp];exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · rw [quantExtendNeg];exact memberHead _ _

theorem allElimPrefixCoreValid (x p t w e:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(ht:at1 termHeightPR (eval t v)≠Z)
    (hc:∀i:M,at2 varPR (eval t v) i=Z):
    ∃ mate:MateData M,mate.Realizes (eval (allElimPrefixCore x p t w e) v):=
  ⟨_,allElimPrefixCoreMate x p t w e v hp ht hc⟩

/-- Source prefix principals are actual retained original formulas. -/
theorem allElimPrefixRules (x p t w:M)(h:member (rawPos (impN (allN x p) (substN p x t))) w):
    member (rawPos (impN (allN x p) (substN p x t))) w∧
    member (rawNeg (allN x p)) (disjExtend (impN (allN x p) (substN p x t)) w):=by
  refine ⟨h,?_⟩;rw [disjExtendImp];exact memberHead _ _

/-- Actual equality-substitution prefix: both positive implications
are expanded. When the source terms have equal numerical values,
identity runs on the two actual substituted formulas. Else the
negative equality atom itself is the true literal. -/
def eqSubstPrefixWord (x p t u w:PR k):PR k:=
  let P:=subst p x t;let Q:=subst p x u
  let root:=imp (eq t u) (imp P Q)
  let w0:=two disjExtendPR root w
  two disjExtendPR (imp P Q) w0

def eqSubstPairCore (x p t u w:PR k):PR k:=pairNode .zero (subst p x u) (subst p x t) (eqSubstPrefixWord x p t u w) .zero

def eqSubstMateCore (x p t u:PR k):PR k:=mateNode p x u t

theorem eqSubstPairCoreMate (x p t u w e:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(ht:at1 termHeightPR (eval t v)≠Z)(hu:at1 termHeightPR (eval u v)≠Z)
    (hc:∀i:M,at2 varPR (eval t v) i=Z)(hc':∀i:M,at2 varPR (eval u v) i=Z)
    (same:at2 termEvalPR (eval t v) (eval e v)=at2 termEvalPR (eval u v) (eval e v)):
    (mateDecode (eval (eqSubstMateCore x p t u) v)).Realizes (eval (eqSubstPairCore x p t u w) v):=by
  let X:=eval x v;let P:=eval p v;let T:=eval t v;let U:=eval u v
  let mate:MateData M:=⟨P,X,U,T⟩
  have valid:mate.Valid:=by
    refine ⟨hp,hu,ht,hc',hc,fun z=>?_⟩
    rw [termEvalClosed U z (eval e v) hu hc',termEvalClosed T z (eval e v) ht hc,same]
  have hm:mateDecode (eval (eqSubstMateCore x p t u) v)=mate:=by unfold eqSubstMateCore;rw [mateNodeRead,mateDecodeEncode]
  rw [hm]
  unfold eqSubstPairCore eqSubstPrefixWord
  simp only [pairNodeExact,Equations.zero,subst,twoE,pairE,imp,eq,binModel,taggedModel,constE]
  change mate.Realizes (pairNodeM Z mate.pos mate.neg (disjExtend (impN mate.neg mate.pos) (disjExtend (impN (eqN T U) (impN mate.neg mate.pos)) (eval w v))) Z)
  apply mateStart mate valid
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [disjExtendImp];exact memberHead _ _

theorem eqSubstPairCoreValid (x p t u w e:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(ht:at1 termHeightPR (eval t v)≠Z)(hu:at1 termHeightPR (eval u v)≠Z)
    (hc:∀i:M,at2 varPR (eval t v) i=Z)(hc':∀i:M,at2 varPR (eval u v) i=Z)
    (same:at2 termEvalPR (eval t v) (eval e v)=at2 termEvalPR (eval u v) (eval e v)):
    ∃ mate:MateData M,mate.Realizes (eval (eqSubstPairCore x p t u w) v):=
  ⟨_,eqSubstPairCoreMate x p t u w e v hp ht hu hc hc' same⟩

theorem eqSubstFalseLiteral (x p t u w e:PR k)(v:Fin k→M)
    (neq:at2 termEvalPR (eval t v) (eval e v)≠at2 termEvalPR (eval u v) (eval e v)):
    member (rawNeg (eqN (eval t v) (eval u v))) (eval (eqSubstPrefixWord x p t u w) v)∧
    ¬atomTruth (eqN (eval t v) (eval u v)) (eval e v):=by
  refine ⟨?_,?_⟩
  · unfold eqSubstPrefixWord
    simp only [twoE,subst,pairE,imp,eq,binModel,taggedModel,constE]
    change member (rawNeg (eqN (eval t v) (eval u v))) (disjExtend (impN (substN (eval p v) (eval x v) (eval t v)) (substN (eval p v) (eval x v) (eval u v))) (disjExtend (impN (eqN (eval t v) (eval u v)) (impN (substN (eval p v) (eval x v) (eval t v)) (substN (eval p v) (eval x v) (eval u v)))) (eval w v)))
    rw [disjExtendImp,disjExtendImp];exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · change ¬atomTruth (pairN Z (pairN (eval t v) (eval u v))) (eval e v)
    rw [atomEqExact];exact neq

/-- One actual PR dispatcher, not a semantic choice: tag zero carries a
true signed arithmetic literal and its sequent, tag one a paired
identity state. -/
def eqSubstDispatch (x p t u w e:PR k):PR k:=
  eqIf (two termEvalPR t e) (two termEvalPR u e)
    (Aperture.Code.pair (constant 1) (eqSubstPairCore x p t u w))
    (Aperture.Code.pair .zero (Aperture.Code.pair (negativePR (eq t u)) (eqSubstPrefixWord x p t u w)))

theorem eqSubstDispatchValid (x p t u w e:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(ht:at1 termHeightPR (eval t v)≠Z)(hu:at1 termHeightPR (eval u v)≠Z)
    (hc:∀i:M,at2 varPR (eval t v) i=Z)(hc':∀i:M,at2 varPR (eval u v) i=Z):
    let z:=eval (eqSubstDispatch x p t u w e) v
    (F z=O∧∃ mate:MateData M,mate.Realizes (G z))∨
    (F z=Z∧member (F (G z)) (G (G z))∧F (G z)=rawNeg (eqN (eval t v) (eval u v))∧¬atomTruth (eqN (eval t v) (eval u v)) (eval e v)):=by
  unfold eqSubstDispatch
  simp only [eqIfE',twoE,pairE,constE,Equations.zero,negativePR,eq,binModel,taggedModel]
  by_cases same:at2 termEvalPR (eval t v) (eval e v)=at2 termEvalPR (eval u v) (eval e v)
  · rw [ite_eq_left same,fstPair,sndPair];exact .inl ⟨rfl,eqSubstPairCoreValid x p t u w e v hp ht hu hc hc' same⟩
  · rw [ite_eq_right same,fstPair,sndPair,fstPair,sndPair]
    obtain ⟨a,b⟩:=eqSubstFalseLiteral x p t u w e v same
    exact .inr ⟨rfl,a,rfl,b⟩
#print axioms allElimPrefixCoreValid
#print axioms eqSubstDispatchValid
end PALogic.Spec.PA.Signed.PairedIdentity
