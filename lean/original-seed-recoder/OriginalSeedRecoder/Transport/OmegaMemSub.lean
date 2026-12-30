import OriginalSeedRecoder.Transport.OmegaMemHeight
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

def onPt (u x : M) := point (F x) (changeAt u (G x))

@[omega_quote] theorem qonPt (u x : PR 1) (v : M) :
    at1 (onPt u x) v = onPt (at1 u v) (at1 x v) := by simp only [onPt,omega_quote]

theorem onAge (u x : M) : F (onPt u x) = F x := fstPair ..
theorem onTerm (u x : M) : G (onPt u x) = changeAt u (G x) := sndPair ..
theorem onFresh (u : M) : onPt (changeUp u) fresh = fresh := by
  simp only [fresh,onPt,point,fstPair,sndPair,chFresh]
theorem onOver (u s x : M) : onPt (changeUp u) (over s x) = over s (onPt u x) := by
  simp only [onPt,over,point,fstPair,sndPair,chWk]
theorem chAtom (u c f x : M) : changeAt u (atom c f x) = atom c (onPt u f) (changeAt u x) := by
  rw [atom,changeTagged,chArgs,atom,onAge,onTerm]

def chMemN (s x f u : M) :=
  BoolCode.test (changeAt u (mem s x f)) (mem s (onPt u x) (onPt u f))

theorem chMem (u s x f : M) : changeAt u (mem s x f) = mem s (onPt u x) (onPt u f) := by
  refine byMem (fun t x f u => changeAt u (mem t x f) = mem t (onPt u x) (onPt u f))
    ⟨chMemN (F sym) (F (G sym)) (F (G (G sym))) (G (G (G sym))),?_⟩
    (fun k => changeUp (changeUp k))
    ⟨changeUp (changeUp sym),by intro j;simp only [omega_quote]⟩ ?_ ?_ s x f u
  · intro v;simp only [chMemN,omega_quote,BoolCode.test_iff]
  · intro x f a;rw [memZero,chDouble,chAtom,memZero,onTerm]
  · intro t x f a l r
    rw [memSucc,eqSucc,changeUni,chArr,chQuant,chEquiv,l,r,
      onFresh,onOver,onOver,onOver,onFresh,chDouble,chAtom,onOver,chFresh,memSucc,eqSucc]

theorem chEqual (u s x y : M) : changeAt u (equal s x y) = equal s (onPt u x) (onPt u y) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [eqZero,chDouble,chEqt,eqZero,onTerm,onTerm]
  · rw [eqSucc,chQuant,chEquiv,chMem,chMem,onFresh,onOver,onOver,eqSucc]

theorem onNormal {p : M} (h : machine.normal (G p)) : onPt (raising Z Z) p = p := by
  rw [onPt,point,chStrong h,pair_decode]
theorem nMem {x f : M} (s : M) (u : machine.normal (G x)) (v : machine.normal (G f)) :
    machine.normal (mem s x f) := by rw [←chNormal,chMem,onNormal u,onNormal v]
theorem nEqual {x f : M} (s : M) (u : machine.normal (G x)) (v : machine.normal (G f)) :
    machine.normal (equal s x f) := by rw [←chNormal,chEqual,onNormal u,onNormal v]

theorem wkMem (s x f : M) :
    wk (mem s x f) = mem s (onPt (raising Z O) x) (onPt (raising Z O) f) := by rw [←chRaise,chMem]
theorem wkEqual (s x f : M) :
    wk (equal s x f) = equal s (onPt (raising Z O) x) (onPt (raising Z O) f) := by rw [←chRaise,chEqual]
theorem plugMem (s x f i a : M) :
    machine.plug (mem s x f) i a = mem s (onPt (plugging i a) x) (onPt (plugging i a) f) := by
  rw [←changePlug,chMem]
theorem plugEqual (s x f i a : M) :
    machine.plug (equal s x f) i a = equal s (onPt (plugging i a) x) (onPt (plugging i a) f) := by
  rw [←changePlug,chEqual]

#print axioms chMem
#print axioms chEqual
#print axioms nMem
end Aperture.PRA.Finite.View
