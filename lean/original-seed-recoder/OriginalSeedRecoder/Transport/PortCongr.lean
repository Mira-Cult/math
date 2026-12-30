import OriginalSeedRecoder.Transport.PortCongrAtom

/-! Internal equations for set-transport. The absolute variable levels and the incoming-use shift are independent fields. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open JourneyLaw
open Exec (ltLit)
open Checker (bin underM)
variable (v s i n f r l u : M)

theorem congrNeg (a : M) :
    congrN v s (pairN (lit 3) a) i n f r l u =
      bindN (feedN u (congrN v s a i n r f (S l) (useN (S l ⊕ₚ delayN (S s) i a) l))) := by
  rw [←directC,negJ]
  simp only [singleArm _ (low (show 3 ≤ 8 by decide)),firstArm _ (low (show 3 ≤ 8 by decide))]
  simp only [Walk.transport,firstC,finishC,at1,half,firstRet,fs,fu,fl,fi,fg,fn,fe,fr,frameN,pra_eval] <;> rfl

theorem congrImp (a b : M) :
    congrN v s (bin 4 a b) i n f r l u =
      let k := S l ⊕ₚ delayN (S s) i b
      let x := congrN v s a i n r f k (useN (k ⊕ₚ delayN (S s) i a) l)
      bindN (congrN v s b i n f r (S l) (feedN u x)) := by
  rw [bin,←directC,pairJ _ (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide))]
  have e : Arm (lit 4 : M) 4 := low (by decide)
  simp only [doubleArm _ e,firstArm _ e,secondArm _ e]
  simp only [Walk.transport,firstC,secondC,finishC,at1,half,firstRet,full,lastRet,
    fs,fu,fl,fi,fg,fn,fe,fr,frameN,pra_eval,↓reduceIte] <;> rfl

theorem congrAnd (a b : M) :
    congrN v s (bin 5 a b) i n f r l u =
      let k := S (S (S l))
      let x := congrN v s a i n f r k (useN (k ⊕ₚ delayN (S s) i a) (S l))
      let y := congrN v s b i n f r k (useN (k ⊕ₚ delayN (S s) i b) (S (S l)))
      bindN (feedN u (bindN (bindN (feedN (feedN (varN (lit 2)) x) y)))) := by
  rw [bin,←directC,pairJ _ (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide))]
  have e : Arm (lit 5 : M) 5 := low (by decide)
  simp only [doubleArm _ e,firstArm _ e,secondArm _ e]
  simp (config := {decide := true}) only [Walk.transport,firstC,secondC,finishC,at1,half,firstRet,
    full,lastRet,fs,fu,fl,fi,fg,fn,fe,fr,frameN,plus3,plus2,pra_eval,ite_false] <;> rfl

theorem congrOr (a b : M) :
    congrN v s (bin 6 a b) i n f r l u =
      let k := S (S (S l))
      let x := congrN v s a i n f r k (useN (k ⊕ₚ delayN (S s) i a) (S (S l)))
      let y := congrN v s b i n f r k (useN (k ⊕ₚ delayN (S s) i b) (S (S l)))
      bindN (bindN (feedN (feedN u (bindN (feedN (varN (lit 2)) x))) (bindN (feedN (varN O) y)))) := by
  rw [bin,←directC,pairJ _ (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide))]
  have e : Arm (lit 6 : M) 6 := low (by decide)
  simp only [doubleArm _ e,firstArm _ e,secondArm _ e]
  simp (config := {decide := true}) only [Walk.transport,firstC,secondC,finishC,at1,half,firstRet,
    full,lastRet,fs,fu,fl,fi,fg,fn,fe,fr,frameN,plus3,plus2,pra_eval,ite_false] <;> rfl

theorem congrAll (t a : M) :
    congrN v s (bin 7 t a) i n f r l u =
      let j := underM (S s) i t
      let k := newLN t (S l)
      let x := congrN v s a j (newNN t (S l) n) f r k (inputUN t l (k ⊕ₚ delayN (S s) j a))
      feedN (bindN (bindN x)) u := by
  rw [bin,←directC,quantJ _ (leR (lit 7))]
  have e : Arm (lit 7 : M) 7 := low (by decide)
  simp only [singleArm _ e,firstArm _ e]
  simp only [Walk.transport,firstC,finishC,at1,half,firstRet,fs,fu,fl,fi,fg,fn,fe,fr,frameN,pra_eval,↓reduceIte] <;> rfl

theorem congrEx' {b : M} (h : lit 8 ≤ₚ b) (t a : M) :
    congrN v s (pairN b (pairN t a)) i n f r l u =
      let j := underM (S s) i t
      let k := newLN t (S l)
      let x := congrN v s a j (newNN t (S l) n) f r (S k) (useN (S k ⊕ₚ delayN (S s) j a) k)
      bindN (feedN u (bindN (bindN (feedN (outUN t) x)))) := by
  rw [←directC,quantJ _ (leTrans (leStep _) h)]
  rcases ltOrEq h with h|h
  · have e := high h
    simp only [singleArm _ e,firstArm _ e]
    simp (config := {decide := true}) only [Walk.transport,firstC,finishC,at1,half,firstRet,
      fs,fu,fl,fi,fg,fn,fe,fr,frameN,pra_eval,ite_false] <;> rfl
  · subst b
    have e : Arm (lit 8 : M) 8 := low (by decide)
    simp only [singleArm _ e,firstArm _ e]
    simp (config := {decide := true}) only [Walk.transport,firstC,finishC,at1,half,firstRet,
      fs,fu,fl,fi,fg,fn,fe,fr,frameN,pra_eval,ite_false] <;> rfl

theorem congrEx (t a : M) :
    congrN v s (bin 8 t a) i n f r l u =
      let j := underM (S s) i t
      let k := newLN t (S l)
      let x := congrN v s a j (newNN t (S l) n) f r (S k) (useN (S k ⊕ₚ delayN (S s) j a) k)
      bindN (feedN u (bindN (bindN (feedN (outUN t) x)))) :=
  congrEx' v s i n f r l u (leR _) t a

#print axioms congrImp
#print axioms congrEx'
end Aperture.PRA.Finite.Expr.Plain
