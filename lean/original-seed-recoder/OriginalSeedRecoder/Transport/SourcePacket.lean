import OriginalSeedRecoder.Transport.SourceNames
import OriginalSeedRecoder.Transport.OmegaLogicHeight
import OriginalSeedRecoder.Transport.OmegaLogicLaws

/-! Each elaboration result is one arithmetic triple (type, printed program,
    certificate). Its combinators are plain PR operations, not existential
    selection. The independent program field is later checked against the
    numerical emitter. There is no call to a decoder of raw proofs. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open View (arr vWk hWk hArr)

def box (t p c : M) := pairN t (pairN p c)
def program (w : M) := F (G w)
def deriv (w : M) := G (G w)
def variableAt (g i : M) := box (slot i g) (varN i) (varCert i)
def fetchAt (g j : M) := variableAt g (ago (width g) j)
def introA (a u : M) := box (arrow a (F u)) (bindN (program u))
  (bindACert a (F u) (program u) (deriv u))
def introU (u : M) := box (uni (F u)) (bindN (program u))
  (bindUCert (F u) (program u) (deriv u))
def callAt (i f u : M) := box (opened (hi (F f)) i) (feedN (program f) (program u))
  (feedCert (lo (F f)) (hi (F f)) i (program f) (program u) (deriv f) (deriv u))
def insertAt (t i w f : M) := box t (sealN (program f) w)
  (sealCert (lo (F f)) i (program f) w (deriv f))
def repeatAt (t i f : M) := box t (replayN (program f))
  (replayCert (lo (F f)) i (program f) (deriv f))
def castAt (t i u : M) := box t (program u) (castCert i (F u) (deriv u))
def lamAt (a u : M) := introA (wk a) u
def appAt (f u : M) := callAt (number Z) f u

def Proves (B : Backend) (v d D g w p t : M) :=
  F w = t ∧ program w = p ∧ Has B v d D g p t (deriv w)
def provesN (B : Backend) (v d D g w p t : M) :=
  both (BoolCode.test (F w) t) (both (BoolCode.test (program w) p)
    (hasN B v d D g p t (deriv w)))

variable {B : Backend} {v d D g p t x y a b i j f u q m r : M}

theorem provesIff : provesN B v d D g u p t = O ↔ Proves B v d D g u p t := by
  simp only [provesN,BoolCode.both_iff,BoolCode.test_iff,Has,Proves]

theorem boxIff : Proves B v d D g (box a x y) p t ↔ a = t ∧ x = p ∧ Has B v d D g p t y := by
  simp only [Proves,box,program,deriv,fstPair,sndPair]

theorem atI (h : At i g t) :
    Proves B v d D g (variableAt g i) (varN i) t := by
  rw [variableAt,boxIff]
  exact ⟨h.2,rfl,Plain.here h⟩

theorem Var.get (h : Var g j t) :
    Proves B v d D g (fetchAt g j) (useN (width g) j) t := atI h.2

theorem Proves.bindA (h : Proves B v d (consN O D) (consN a (weak g)) u p b)
    (n : Neat g) (x : valid a) (y : valid b) (w : height (arrow a b) ≤ₚ d) :
    Proves B v d D g (introA a u) (bindN p) (arrow a b) := by
  simp only [introA,boxIff,h.1,h.2.1]
  rw [heightArrow] at w
  exact ⟨True.intro,True.intro,Plain.bindA n x y (supLt.mp w).1 (supLt.mp w).2 h.2.2⟩

theorem Proves.bindU (h : Proves B v d (consN Z D) (lift (weak g)) u p a)
    (n : Clean g) (x : valid a) (w : height (uni a) ≤ₚ d) :
    Proves B v d D g (introU u) (bindN p) (uni a) := by
  simp only [introU,boxIff,h.1,h.2.1]
  rw [heightUni] at w
  exact ⟨True.intro,True.intro,Plain.bindU n.1 n.2 x w h.2.2⟩

theorem Proves.apply (e : Proves B v d D g f p (arrow a b))
    (h : Proves B v d D g u q (opened a i)) (n : Numeric D i) :
    Proves B v d D g (callAt i f u) (feedN p q) (opened b i) := by
  simp only [callAt,boxIff,e.1,e.2.1,h.2.1,arrow,hiTree,loTree]
  exact ⟨True.intro,True.intro,Plain.applyAt n e.2.2 h.2.2⟩

theorem Proves.lam (h : Proves B v d (consN O D) (consN (wk a) (weak g)) u p (wk b))
    (n : Neat g) (x : valid a) (y : valid b) (w : height (arr a b) ≤ₚ d) :
    Proves B v d D g (lamAt a u) (bindN p) (arr a b) :=
  h.bindA n (vWk x) (vWk y) w

theorem Proves.app (e : Proves B v d D g f p (arr a b))
    (h : Proves B v d D g u q a) (na : machine.normal a) (nb : machine.normal b) :
    Proves B v d D g (appAt f u) (feedN p q) b := by
  have k : Proves B v d D g u q (opened (wk a) (number Z)) := by
    rw [openedWk _ _ na];exact h
  have l := Proves.apply (a:=wk a) (b:=wk b) e k (numLit D Z)
  rw [openedWk _ _ nb] at l
  exact l

theorem Proves.wire (h : Proves B v d D g u p (uni a))
    (n : machine.normal i) (w : Wired B v d r (opened a i) t) :
    Proves B v d D g (insertAt t i r u) (sealN p r) t := by
  simp only [insertAt,boxIff,h.1,h.2.1,uni,loTree]
  exact ⟨True.intro,True.intro,Plain.useWire n h.2.2 w⟩

theorem Proves.move (h : Proves B v d D g u p (uni a))
    (n : machine.normal i) (w : B.k.Moves d (Exec.gapAt O) O (opened a i) t) :
    Proves B v d D g (repeatAt t i u) (replayN p) t := by
  simp only [repeatAt,boxIff,h.1,h.2.1,uni,loTree]
  exact ⟨True.intro,True.intro,Plain.moveAt n h.2.2 w⟩

theorem Proves.cvt (h : Proves B v d D g u p a) (e : Cast D g a t i) :
    Proves B v d D g (castAt t i u) p t := by
  simp only [castAt,boxIff,h.1,h.2.1]
  exact ⟨True.intro,True.intro,Plain.convert e h.2.2⟩

#print axioms Proves.app
#print axioms Proves.lam
#print axioms Proves.wire
end Aperture.PRA.Finite.Expr.Plain
