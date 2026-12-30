import OriginalSeedRecoder.Transport.OmegaLogicM
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

theorem supSame (x : M) : supN x x = x := Exec.large (leR _) _ _
theorem supZero (x : M) : supN x Z = x := Exec.large (leZ _) _ _
theorem supLeft {x y : M} (h : y ≤ₚ x) : supN x y = x := Exec.large h _ _
theorem supRight {x y : M} (h : x ≤ₚ y) : supN x y = y := by
  rcases ltOrEq h with l|rfl
  · exact Exec.small l _ _
  · exact supSame _
theorem supComm (x y : M) : supN x y = supN y x := by
  rcases leOrLt x y with h|h
  · rw [supRight h,supLeft h]
  · have g := leTrans (leStep _) h
    rw [supRight g,supLeft g]

theorem vWk {a : M} (u : valid a) : valid (wk a) := mobileShift u Z O
theorem hWk {a : M} (u : valid a) : height (wk a) = height a := heightShift u Z O

theorem vArrow {a b : M} (u : valid a) (v : valid b) : valid (arrow a b) :=
  (mobileArrow ..).mpr ⟨u,v⟩
theorem vUni {a : M} (u : valid a) : valid (uni a) := (mobileUni ..).mpr u
theorem vBot : valid (bot : M) := mobileRigid .. 
theorem hBot : height (bot : M) = Z := heightRigid _

theorem vArr {a b : M} (u : valid a) (v : valid b) : valid (arr a b) :=
  vArrow (vWk u) (vWk v)
theorem hArr {a b : M} (u : valid a) (v : valid b) :
    height (arr a b) = S (supN (height a) (height b)) := by
  rw [arr,heightArrow,hWk u,hWk v]
theorem vNeg {a : M} (u : valid a) : valid (neg a) := vArr u vBot
theorem hNeg {a : M} (u : valid a) : height (neg a) = S (height a) := by
  rw [neg,hArr u vBot,hBot,supZero]
theorem vDouble {a : M} (u : valid a) : valid (double a) := vNeg (vNeg u)
theorem hDouble {a : M} (u : valid a) : height (double a) = S (S (height a)) := by
  rw [double,hNeg (vNeg u),hNeg u]
theorem vConj {a b : M} (u : valid a) (v : valid b) : valid (conj a b) :=
  vNeg (vArr u (vNeg v))
theorem hConj {a b : M} (u : valid a) (v : valid b) :
    height (conj a b) = S (S (supN (height a) (S (height b)))) := by
  rw [conj,hNeg (vArr u (vNeg v)),hArr u (vNeg v),hNeg v]
theorem vDisj {a b : M} (u : valid a) (v : valid b) : valid (disj a b) :=
  vArr (vNeg u) (vDouble v)
theorem hDisj {a b : M} (u : valid a) (v : valid b) :
    height (disj a b) = S (supN (S (height a)) (S (S (height b)))) := by
  rw [disj,hArr (vNeg u) (vDouble v),hNeg u,hDouble v]
theorem vEquiv {a b : M} (u : valid a) (v : valid b) : valid (equiv a b) :=
  vConj (vArr u v) (vArr v u)
theorem hEquiv {a b : M} (u : valid a) (v : valid b) :
    height (equiv a b) = S (S (S (S (supN (height a) (height b))))) := by
  rw [equiv,hConj (vArr u v) (vArr v u),hArr u v,hArr v u,supComm (height b),
    supRight (leStep _)]
theorem vAtom (c p a : M) : valid (atom c p a) :=
  (mobileTagged ..).mpr (Or.inr (Equations.nz _))
theorem hAtom (c p a : M) : height (atom c p a) = Z := heightTagged ..
theorem vAtNum (p a : M) : valid (atNum p a) := (mobileTagged ..).mpr (Or.inl rfl)
theorem hAtNum (p a : M) : height (atNum p a) = Z := heightTagged ..

theorem vNumeral (x : M) : valid (numeral x) :=
  vUni (vArr (vArrow (vAtNum ..) (vAtNum ..)) (vArr (vAtNum ..) (vAtNum ..)))
theorem hNumeral (x : M) : height (numeral x) = lit 3 := by
  rw [numeral,heightUni,hArr (vArrow (vAtNum ..) (vAtNum ..)) (vArr (vAtNum ..) (vAtNum ..)),
    heightArrow,hArr (vAtNum ..) (vAtNum ..)]
  simp only [hAtNum,supSame]
  rfl
theorem vQuant {a : M} (s : M) (u : valid a) : valid (quant s a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [quantZero];exact vArrow (vNumeral _) u
  · rw [quantSucc];exact vUni u
theorem hQuant (s a : M) : height (quant s a) = qH s (height a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [quantZero,heightArrow,hNumeral,qH,condZ]
  · rw [quantSucc,heightUni,qH,condS]

#print axioms hEquiv
#print axioms hQuant
end Aperture.PRA.Finite.View
