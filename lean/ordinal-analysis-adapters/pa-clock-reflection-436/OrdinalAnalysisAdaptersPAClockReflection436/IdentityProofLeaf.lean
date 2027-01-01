import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofValidity
import PALogic.NumericCheck.PATermPR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] termEvalPR
/-- Literal arithmetic atom truth at a supplied numerical environment,
computed by the existing original PA evaluator. -/
def atomTruthPR :PR 2:=
  let a:=PR.proj (0:Fin 2)
  let e:=PR.proj (1:Fin 2)
  let l:=two termEvalPR (one first (one second a)) e
  let r:=two termEvalPR (one second (one second a)) e
  chooseZero (one first a) (eqIf l r (constant 1) .zero) (ltIf l r (constant 1) .zero)
def atomTruth (a e:M):Prop:=at2 atomTruthPR a e=O
theorem atomEqExact (a b e:M):atomTruth (pairN Z (pairN a b)) e↔at2 termEvalPR a e=at2 termEvalPR b e := by
  unfold atomTruth atomTruthPR at2
  rw [chooseE]
  simp only [oneE,Equations.proj,fE,gE]
  change cond (F (pairN Z (pairN a b))) _ _=O↔_
  rw [fstPair,condZ,eqIfE']
  simp only [oneE,twoE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if at2 termEvalPR (F (G (pairN Z (pairN a b)))) e= at2 termEvalPR (G (G (pairN Z (pairN a b)))) e then O else Z)=O↔_
  rw [sndPair,fstPair,sndPair]
  by_cases h:at2 termEvalPR a e=at2 termEvalPR b e
  · rw [ite_eq_left h];exact ⟨fun _=>h,fun _=>rfl⟩
  · rw [ite_eq_right h];exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun e=>False.elim (h e)⟩
theorem atomLtExact (a b e:M):atomTruth (pairN O (pairN a b)) e↔at2 termEvalPR a e<ₚat2 termEvalPR b e := by
  unfold atomTruth atomTruthPR at2
  let v:=push (pairN O (pairN a b)) (push e Fin.elim0)
  change eval _ v=O↔_
  rw [chooseE,oneE,Equations.proj,fE]
  change cond (F (pairN O (pairN a b))) _ _=O↔_
  rw [fstPair,condNZ (show (O:M)≠Z from Equations.nz _)]
  have l:eval (two termEvalPR (one first (one second (.proj 0))) (.proj 1)) v=at2 termEvalPR a e:=by
    simp only [twoE,oneE,Equations.proj,fE,gE]
    change at2 termEvalPR (F (G (pairN O (pairN a b)))) e=_
    rw [sndPair,fstPair]
  have r:eval (two termEvalPR (one second (one second (.proj 0))) (.proj 1)) v=at2 termEvalPR b e:=by
    simp only [twoE,oneE,Equations.proj,gE]
    change at2 termEvalPR (G (G (pairN O (pairN a b)))) e=_
    rw [sndPair,sndPair]
  by_cases h:at2 termEvalPR a e<ₚat2 termEvalPR b e
  · have t:eval (two termEvalPR (one first (one second (.proj 0))) (.proj 1)) v<ₚeval (two termEvalPR (one second (one second (.proj 0))) (.proj 1)) v:=by rw [l,r];exact h
    rw [ltIfYes _ _ _ _ _ t,constE];exact ⟨fun _=>h,fun _=>rfl⟩
  · have t:eval (two termEvalPR (one second (one second (.proj 0))) (.proj 1)) v≤ₚeval (two termEvalPR (one first (one second (.proj 0))) (.proj 1)) v:=by rw [l,r];exact (leOrLt _ _).resolve_right h
    rw [ltIfNo _ _ _ _ _ t,Equations.zero];exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun e=>False.elim (h e)⟩
def trueLiteralPR :PR 2:=eqIf (two atomTruthPR (one formP (.proj 0)) (.proj 1)) (constant 1)
  (positivePR (one formP (.proj 0))) (negativePR (one formP (.proj 0)))
def trueLiteral (p e:M):M:=at2 trueLiteralPR p e
theorem trueLiteralExact (p e:M):trueLiteral p e=if atomTruth (formM p) e then rawPos (formM p) else rawNeg (formM p) := by
  unfold trueLiteral trueLiteralPR at2
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,pairE,Equations.zero,positivePR,negativePR]
  rfl
/-- The actual terminal proof code has an atomic (equality or strict
inequality) principal and literally prints a true signed atom already
in the sequent. The atom test uses the existing numeric term evaluator,
including arbitrary PRA model inputs. -/
theorem identityLeaf (p i e:M)(h:validIdentity p)(stop:F (ruleM p i)=Z):
    (F (formM p)=Z∨F (formM p)=O)∧member (trueLiteral p e) (seqM p)∧
    ((trueLiteral p e=rawPos (formM p)∧atomTruth (formM p) e)∨
      (trueLiteral p e=rawNeg (formM p)∧¬atomTruth (formM p) e)) := by
  have ph:phM p=Z:=h.2.2.2.1.resolve_right (fun q=>(phaseOnePreserve p i h q).1 stop)
  have atom:F (formM p)=Z∨F (formM p)=O:=by
    let a:=formM p
    have eq:pairN (F a) (G a)=a:=decodePair _
    by_cases z:F a=Z
    · exact .inl z
    by_cases o:F a=O
    · exact .inr o
    by_cases h3:F a=lit 3
    · have ee:pairN (lit 3) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,←h3,decodePair]
      rw [ruleAtZero p i ph] at stop
      change F (principalM (rawPos a) i)=Z at stop
      rw [←ee,principalImpPos,Signed.pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    by_cases h4:F a=lit 4
    · have ee:pairN (lit 4) (G a)=a:=by rw [←h4,decodePair]
      rw [ruleAtZero p i ph] at stop
      change F (principalM (rawPos a) i)=Z at stop
      rw [←ee,principalNegPos,Signed.pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    by_cases h5:F a=lit 5
    · have ee:pairN (lit 5) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,←h5,decodePair]
      rw [ruleAtZero p i ph] at stop
      change F (principalM (rawPos a) i)=Z at stop
      rw [←ee,principalAllPos,Signed.pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    have e:=formOther (F a) (G a) z o h3 h4 h5
    rw [eq] at e
    exact False.elim (h.1 e)
  refine ⟨atom,?_⟩
  rw [trueLiteralExact]
  by_cases ht:atomTruth (formM p) e
  · rw [ite_eq_left ht];exact ⟨h.2.1,.inl ⟨rfl,ht⟩⟩
  · rw [ite_eq_right ht];exact ⟨h.2.2.1,.inr ⟨rfl,ht⟩⟩
#print axioms atomEqExact
#print axioms atomLtExact
#print axioms identityLeaf
end PALogic.Spec.PA.Signed.Identity
