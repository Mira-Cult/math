import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroGoodModel
import OriginalSeedRecoder.Transport.ZeroPayloadRead
import OriginalSeedRecoder.Transport.ZeroEntries
import OriginalSeedRecoder.Transport.ZeroSpecialize

/-! A call never performs proof search. A closure opens the given body
certificate. A moved or wired function produces a contravariant
argument transport and a covariant return transport. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvLit put)
open Kont (callCert moveCert wireCert)
variable {γ d root x k y j a b f l p q i s h w z r c t m u : M}

def callGuardNext (b i h m r l c s : M) :=
  let dom := lo (ty l)
  let cod := hi (ty l)
  let t := opened dom i
  ready t (guardCert (P h) m (Exec.flip r) t c)
    (callCert dom cod i l (moveCert (opened b i) s))
def callWireNext (d a b i l c s : M) :=
  let dom := lo (ty l)
  let cod := hi (ty l)
  ready (opened a i) c (wireCert (opened dom i)
    (callCert dom cod i (protectedCert d l) (wireCert (opened b i) s)))
def callClosNext (a b i l q c s : M) :=
  building (opened b i) (consN (opened a i) (ty l)) (special q Z i) (consCert c l) s
def callNext (d a b i f c s : M) :=
  let l := lo f
  let g := aux f
  eqv (kind f) (lit 2) (callClosNext a b i l (qOf g) c s)
    (eqv (kind f) (lit 4) (callGuardNext b i (aOf g) (bOf g) (iOf g) l c s)
      (callWireNext d a b i l c s))


declare_model_quote qZCallNext for callNext [a, b, c, d, e, f, g] unfolding [callNext, callGuardNext, callClosNext, callWireNext]


theorem callGuardStep (root : M) (num : Numeric Z i)
    (arg : Holds actual W γ d x y (opened a i) c)
    (kn : Kont actual runTime γ d k j (opened b i) s)
    (child : Val actual W γ d l) (bound : h ≤ₚ d)
    (v : actual.Moves h m r (ty l) (arrow a b)) :
    Adv γ d root x (put 3 (Exec.guardBox h m r (px l)) k) y (put 3 (Exec.guardBox h m r (py l)) j)
      (callGuardNext b i h m r l c s) := by
  have mv := actualMoves.mp v
  obtain ⟨nz,shape,_⟩ := (movingArr ..).mp (movingFlip mv)
  have hf := child.holds
  rw [shape] at hf mv
  have posh := pos nz
  have hS : moving (S (P h)) m r (arrow (lo (ty l)) (hi (ty l))) (arrow a b) := by
    rw [posh];exact mv
  obtain ⟨dom,cod⟩ := movingContravariant hS
  have small : P h ≤ₚ d := leTrans (leStep (P h)) (by rw [posh];exact bound)
  have held := Holds.guard small (movingPlug dom Z i) arg
  have ret := Kont.transport small (actualMoves.mpr (movingPlug cod Z i)) kn
  have stack := Kont.call (H:=runTime) num hf ret
  have run := Exec.applyGuard d γ root x k y j (P h) m r (px l) (py l)
  rw [posh] at run
  exact advances run (Good.ready root held stack)

theorem callWireStep (root : M) (num : Numeric Z i)
    (arg : Holds actual W γ d x y (opened a i) c)
    (kn : Kont actual runTime γ d k j (opened b i) s)
    (child : Val actual W γ d l) (o : wt w = lit 2)
    (v : actual.Wires d w z r (ty l) (arrow a b)) (ok : WireOK W γ w) :
    Adv γ d root x (put 3 (wrappedA (F (wd w)) (G (wd w)) z r (px l)) k)
      y (put 3 (wrappedA (P (F w)) (P (F w)) z r (py l)) j)
      (callWireNext d a b i l c s) := by
  have card0 := actualWires.mp v
  have wire0 := WIff.mp ok
  rw [arrEq o] at card0 wire0
  obtain ⟨_,hu,hv,shape,_,_,_,dom,cod⟩ := (cardArr ..).mp card0
  have hf := child.holds
  rw [shape] at hf
  have A : lo (arrow a b) = a := loTree ..
  have B : hi (arrow a b) = b := hiTree ..
  rw [A] at dom;rw [B] at cod
  have ret := Kont.wire (H:=runTime) (actualWires.mpr (cardPlug cod Z i))
    (WIff.mpr (wellWire_childR wire0)) kn
  have call := Kont.call (H:=runTime) num hf.install ret
  have stk := Kont.wire (H:=runTime) (actualWires.mpr (cardPlug (cardFlip dom) Z i))
    (WIff.mpr (wellWire_childL wire0)) call
  rw [hu,hv] at stk
  exact advances (Exec.applyArrow d γ root x k y j _ _ (px l) _ _ (py l) z r)
    (Good.ready root arg stk)

theorem onCall (root : M) (num : Numeric Z i)
    (hf : Holds actual W γ d p q (arrow a b) f)
    (arg : Holds actual W γ d x y (opened a i) c)
    (kn : Kont actual runTime γ d k j (opened b i) s) :
    Adv γ d root x (put 3 p k) y (put 3 q j) (callNext d a b i f c s) := by
  rcases hf.view.2 with ⟨_,_,_,e⟩ | ⟨_,_,_,_,e,_⟩ | ⟨tag,en,x0,y0,e,n,u,wb⟩ |
      ⟨_,_,_,_,e,_⟩ | ⟨tag,child,x0,y0,bnd,h⟩ | ⟨tag,child,x0,y0,o,h,ww⟩ | ⟨_,_,_,_,o,h,_⟩
  · exact False.elim (rigidArrow _ _ _ e.symm)
  · exact False.elim (tagArrow _ _ _ _ _ e.symm)
  · have A := congrArg lo e
    have B := congrArg hi e
    simp only [arrow,loTree,hiTree] at A B
    rw [← A,← B] at u
    rw [x0,y0,callNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    have body := u.openA (actualPreserves M) n num
    exact advances (Exec.applyClosure d γ root x k y j _ _ _ _)
      (Good.build x y root body wb (Entries.cons arg en.entries) kn)
  · exact False.elim (arrowUni _ _ _ e)
  · rw [x0,y0,callNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    exact callGuardStep root num arg kn child bnd h
  · rw [x0,y0,callNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    exact callWireStep root num arg kn child o h ww
  · exact False.elim (arrowUni _ _ _ (boxOut o (actualWires.mp h)))

#print axioms onCall
end Aperture.PRA.Finite.Expr.Data
