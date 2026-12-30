import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroGoodModel
import OriginalSeedRecoder.Transport.ZeroPayloadRead
import OriginalSeedRecoder.Transport.ZeroEntries
import OriginalSeedRecoder.Transport.ZeroSpecialize

/-! Opening a name uses the same specialization operator as a call,
but first raises the captured environment. A guard crosses one live
binder and a wire advances its numerical offset. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvLit put)
open Kont (openingCert moveCert wireCert)
variable {γ d root x k y j a b f l p q i s h w z r c t m u : M}

def openGuardNext (a i l s : M) :=
  ready (ty l) l (openingCert (lo (ty l)) i (moveCert (opened a i) s))
def openWireNext (d a i l s : M) :=
  ready (ty l) (protectedCert d l) (openingCert (lo (ty l)) i (wireCert (opened a i) s))
def openClosNext (d a i l q s : M) :=
  building (opened a i) (lift (ty l)) (special q Z i) (raised d l) s
def openNext (d a i f s : M) :=
  let l := lo f
  eqv (kind f) (lit 3) (openClosNext d a i l (qOf (aux f)) s)
    (eqv (kind f) (lit 4) (openGuardNext a i l s) (openWireNext d a i l s))


declare_model_quote qZOpenNext for openNext [a, b, c, d, e] unfolding [openNext, openGuardNext, openClosNext, openWireNext]


theorem openGuardStep (root : M) (nn : machine.normal i)
    (kn : Kont actual runTime γ d k j (opened a i) s)
    (child : Val actual W γ d l) (bound : h ≤ₚ d)
    (v : actual.Moves h m r (ty l) (uni a)) :
    Adv γ d root (Exec.guardBox h m r (px l)) (put 4 Z k)
      (Exec.guardBox h m r (py l)) (put 4 Z j) (openGuardNext a i l s) := by
  have mv := actualMoves.mp v
  obtain ⟨nz,shape,_⟩ := (movingAll ..).mp (movingFlip mv)
  rw [shape] at mv
  have posh := pos nz
  have hS : moving (S (P h)) m r (uni (lo (ty l))) (uni a) := by
    rw [posh];exact mv
  have under := (movingUni ..).mp hS
  have small : P h ≤ₚ d := leTrans (leStep (P h)) (by rw [posh];exact bound)
  have ret := Kont.transport small (actualMoves.mpr (movingPlug under Z i)) kn
  have stack := Kont.opening nn ret
  rw [← shape] at stack
  have run := Exec.openGuard d γ root k j (P h) m r (px l) (py l)
  rw [posh] at run
  exact advances run (Good.ready root child.holds stack)

theorem openWireStep (root : M) (nn : machine.normal i)
    (kn : Kont actual runTime γ d k j (opened a i) s)
    (child : Val actual W γ d l) (o : wt w = lit 3)
    (v : actual.Wires d w z r (ty l) (uni a)) (ok : WireOK W γ w) :
    Adv γ d root (wrappedU (wd w) z r (px l)) (put 4 Z k)
      (wrappedU (P (F w)) z r (py l)) (put 4 Z j) (openWireNext d a i l s) := by
  have card0 := actualWires.mp v
  have wire0 := WIff.mp ok
  rw [boxEq o] at card0 wire0
  obtain ⟨_,hu,shape,_,_,_,under⟩ := (cardBox ..).mp card0
  have A : lo (uni a) = a := loTree ..
  rw [A] at under
  have ret := Kont.wire (H:=runTime) (actualWires.mpr (cardPlug under Z i))
    (WIff.mpr (wellWire_under wire0)) kn
  rw [hu] at ret
  have stk := Kont.opening nn ret
  rw [← shape] at stk
  exact advances (Exec.openPair d γ root k j _ (px l) _ (py l) z r)
    (Good.ready root child.holds.install stk)

theorem onOpen (root : M) (nn : machine.normal i)
    (hf : Holds actual W γ d x y (uni a) f)
    (kn : Kont actual runTime γ d k j (opened a i) s) :
    Adv γ d root x (put 4 Z k) y (put 4 Z j) (openNext d a i f s) := by
  rcases hf.view.2 with ⟨_,_,_,e⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ |
    ⟨tag,en,x0,y0,e,n,mob,u,wb⟩ | ⟨tag,child,x0,y0,bnd,h⟩ | ⟨_,_,_,_,o,h,_⟩ | ⟨tag,child,x0,y0,o,h,ww⟩
  · exact False.elim (rigidUni _ _ e.symm)
  · exact False.elim (tagUni _ _ _ _ e.symm)
  · exact False.elim (arrowUni _ _ _ e.symm)
  · have A := congrArg lo e
    simp only [uni,loTree] at A
    rw [← A] at u
    rw [x0,y0,openNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    have body := u.openU (actualPreserves M) n mob i
    exact advances (Exec.openClosure d γ root k j _ _ _ _)
      (Good.build _ _ root body wb (en.entries.raise mob) kn)
  · rw [x0,y0,openNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    exact openGuardStep root nn kn child bnd h
  · exact False.elim (arrowUni _ _ _ (arrowOut o (actualWires.mp h)).symm)
  · rw [x0,y0,openNext]
    simp (config := {decide := true}) only [kind,tag,eqvLit,↓reduceIte]
    exact openWireStep root nn kn child o h ww

#print axioms onOpen
end Aperture.PRA.Finite.Expr.Data
