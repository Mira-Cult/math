import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticTruthValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR qfTruthPR
/-- Actual finite state: one selected signed true formula, and the
retained original signed sequent. -/
def arithNode (a w:PR k):PR k:=Aperture.Code.pair a w
def arithNodeM (a w:M):M:=pairN a w
def arithForm (p:M):M:=F p
def arithSeq (p:M):M:=G p
def arithRule (p i:M):M:=principalM (arithForm p) i
def arithRulePR :PR 2:=two principalPR (one first (.proj 0)) (.proj 1)

theorem arithRuleRead (p i:M):at2 arithRulePR p i=arithRule p i:=by unfold arithRulePR arithRule arithForm at2;rw [twoE,oneE,Equations.proj,Equations.proj,fE];rfl

/-- QF signed step: at a disjunction both premises are appended and
one true child is selected by the actual numerical truth flag; at a
conjunction the supplied reply selects either (both true); at a
negation the sign is flipped by the original principal operation. -/
def arithNextPR :PR 3:=
  let p:=PR.proj (0:Fin 3);let i:=PR.proj 1;let e:=PR.proj 2
  let r:=two arithRulePR p i
  let tag:=one first r
  let a:=lhsView r;let b:=rhsView r;let w:=one second p
  chooseZero tag p
    (eqIf tag (constant 2)
      (arithNode (eqIf (two signedTruthPR a e) (constant 1) a b) (prepend a (prepend b w)))
      (let ch:=eqIf tag (constant 1) (chooseZero i a b) a
       arithNode ch (prepend ch w)))
def arithNext (p i e:M):M:=at3 arithNextPR p i e

theorem arithNextRead (p i e:M):
    let r:=arithRule p i
    let a:=F (G r);let b:=G (G r);let w:=arithSeq p
    arithNext p i e=if F r=Z then p else if F r=lit 2 then
      arithNodeM (if signedTruth a e then a else b) (consN a (consN b w))
      else let ch:=if F r=O then if i=Z then a else b else a
           arithNodeM ch (consN ch w):=by
  dsimp only
  unfold arithNext arithNextPR at3
  let v:=push p (push i (push e Fin.elim0))
  change eval _ v=_
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vi:eval (PR.proj 1) v=i:=by rw [Equations.proj];rfl
  have ve:eval (PR.proj 2) v=e:=by rw [Equations.proj];rfl
  have vr:eval (two arithRulePR (.proj 0) (.proj 1)) v=arithRule p i:=by rw [twoE,vp,vi,arithRuleRead]
  have vk:eval (one first (two arithRulePR (.proj 0) (.proj 1))) v=F (arithRule p i):=by rw [oneE,fE,vr]
  rw [chooseE,vk]
  by_cases hz:F (arithRule p i)=Z
  · rw [hz,condZ,vp,ite_eq_left rfl]
  · rw [condNZ hz,ite_eq_right hz,eqIfE',vk,constE]
    by_cases ht:F (arithRule p i)=lit 2
    · rw [ite_eq_left ht,ite_eq_left ht];unfold arithNode arithNodeM
      simp only [pairE,eqIfE',oneE,twoE,lhsView,rhsView,fE,gE,vr,ve,vp,prepend,incE,constE]
      rw [show (lit 1:M)=O from rfl]
      by_cases st:signedTruth (F (G (arithRule p i))) e
      · rw [ite_eq_left st,ite_eq_left ((signedTruthExact _ _).mpr st)];rfl
      · rw [ite_eq_right st,ite_eq_right (fun h=>st ((signedTruthExact _ _).mp h))];rfl
    · rw [ite_eq_right ht,ite_eq_right ht];unfold arithNode arithNodeM
      simp only [pairE,eqIfE',oneE,twoE,lhsView,rhsView,fE,gE,vr,vi,vp,prepend,incE,constE,chooseE]
      rw [show (lit 1:M)=O from rfl]
      have condIf (a b c:M):cond a b c=if a=Z then b else c:=by
        by_cases h:a=Z
        · rw [h,condZ,ite_eq_left rfl]
        · rw [condNZ h,ite_eq_right h]
      simp only [condIf]
      rfl

def arithCountPR :PR 1:=one logicalSizePR (one second first)
def arithCount (p:M):M:=at1 arithCountPR p

theorem arithCountRead (p:M):arithCount p=at1 logicalSizePR (G (arithForm p)):=by unfold arithCount arithCountPR arithForm at1;rw [oneE,oneE,gE];rfl
/-- Actual terminal literal remains an output of the state; the
signed truth test is proved separately on the literal atom. -/
def arithTerminalPR :PR 1:=first
#print axioms arithNextRead
#print axioms arithCountRead
end PALogic.Spec.PA.Signed.Arithmetic
