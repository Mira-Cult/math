import OriginalSeedRecoder.Transport.SourceStableRequest

/-! Both recursive cases consume the supplied child certificate exactly
    at the transformed labels, scope and context. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


theorem twiceInterp (e x : M) : twice (interp e x) = interp (wkScope (wkScope e)) x := by
  rw [twice,wkInterp,wkInterp]

theorem underInterp (e s x : M) :
    under (interp (View.enter e s) x) = interp (View.enter (wkScope e) s) x := by
  rw [under,←changeShift]
  have h : raising (O:M) O = changeUp (raising Z O) := (chUpRaise ..).symm
  rw [h,chInterp,chEnter];rfl

theorem pairT (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (ok : Clean g) (ne : View.Normal e)
    (k : Room (connective t (interp e (F a)) (interp e (G a))) d)
    (ih : Promise (G a) v d (nextD t (F a) D) (nextG t a e g) (rightScope t (F a) e)) :
    Proves nativeB v d D g
      (pairCert t (interp e (F a)) (interp e (G a)) (cert (rightScope t (F a) e) (G a)))
      (G (dPair t (descN (F a)) (descN (G a))))
      (arr (double (connective t (interp e (F a)) (interp e (G a))))
        (connective t (interp e (F a)) (interp e (G a)))) := by
  have l := vInterp e (F a)
  have r := vInterp e (G a)
  rcases Plain.three lo hi with rfl | rfl | rfl
  · simp only [connective,eqvHit _ _ rfl] at k
    simp only [nextD,nextG,rightScope,eqvHit _ _ rfl] at ih
    simp only [pairCert,connective,rightScope,dPair,eqvHit _ _ rfl,dimp,sndPair]
    have m := ((k.right l r).twice r)
    rw [twiceInterp] at m
    apply arrowT ok.1 l r k
    rw [twiceInterp]
    exact ih ⟨cleanTwo ok (interpGood ne _) (interpGood ne _),normalScope ..,m⟩
  · simp (config := {decide := true}) only [connective,eqvLit,ite_true,ite_false] at k
    simp (config := {decide := true}) only [pairCert,connective,dPair,eqvLit,ite_true,ite_false,dand,sndPair]
    exact negT ok.1 (vArr l (vNeg r)) k
  · simp (config := {decide := true}) only [connective,eqvLit,ite_false] at k
    simp (config := {decide := true}) only [pairCert,connective,dPair,eqvLit,ite_true,ite_false,dor,sndPair]
    exact arrowNegT ok.1 (vNeg l) (vNeg r) k

theorem binderT (floor : lit 7 ≤ₚ t) (ok : Clean g)
    (k : Room (quantify t (F a) (interp (View.enter e (F a)) (G a))) d)
    (ih : Promise (G a) v d (nextD t (F a) D) (nextG t a e g) (rightScope t (F a) e)) :
    Proves nativeB v d D g
      (binderCert t (F a) (interp (View.enter e (F a)) (G a)) (cert (rightScope t (F a) e) (G a)))
      (G (dQuant t (F a) (descN (G a))))
      (arr (double (quantify t (F a) (interp (View.enter e (F a)) (G a))))
        (quantify t (F a) (interp (View.enter e (F a)) (G a)))) := by
  have z : t ≠ lit 4 := (ltNe (leTrans (Exec.ltLit (show 4 < 7 by decide)) floor)).symm
  have l := vInterp (View.enter e (F a)) (G a)
  by_cases h : t = lit 7
  · simp only [quantify,eqvHit _ _ h] at k
    simp only [nextD,nextG,rightScope,eqvMiss _ _ z] at ih
    simp only [binderCert,quantify,rightScope,dQuant,eqvHit _ _ h,eqvMiss _ _ z,dall,sndPair]
    have m := k.body.under l
    rw [underInterp] at m
    apply quantT ok l k
    rw [underInterp]
    exact ih ⟨qClean ok (interpGood (normalEnter _ _) _) _,normalEnter ..,m⟩
  · simp only [quantify,eqvMiss _ _ h] at k
    simp only [binderCert,quantify,dQuant,eqvMiss _ _ h,dex,sndPair]
    exact negT ok.1 (vQuant _ (vNeg l)) k

#print axioms pairT
#print axioms binderT
end Stable
end Aperture.PRA.Finite.Expr.Plain
