import OriginalSeedRecoder.Arithmetic.PRAFixed
import OriginalSeedRecoder.Arithmetic.PRAStart

/-!
Drop the stage, prefix and history from the certificate obligations.
The packed verifier sees precisely the two machine states and its annotation
row. A separate equality binds the private seed to the source program.
-/
namespace Aperture.PRA
open Bridge Code
structure Transfer where
  check : PR 1
  build : PR 1
  seed : PR 1
  verify : PR 1
  revise : PR 1

namespace Transfer
open Exec
variable (p : Transfer)
variable {M : Type} [Ops M] [Model M]

def value (c : M) := F (G (Joint.driver c))
def width (n : M) := F (at1 p.build n)
def root (n : M) := G (G (at1 p.build n))

def packed (g d r a b z : M) := pairN g (pairN d (pairN r (pairN a (pairN b z))))
def args (d s k z : M) := pairN d (pairN s (pairN k z))

def Good (n a b z : M) :=
  at1 p.verify (packed (F n) (p.width n) (p.root n) a b z) = O
def nextRow (n k z : M) := at1 p.revise (args (p.width n) (at1 p.seed n) k z)

def valid : PR 3 :=
  let c : PR 3 := .proj 2
  let n : PR 3 := .proj 1
  let b := one p.build n
  let u := one first (one first c)
  let a := one first (one second u)
  let q := one second (one first c)
  let input := pair (one first n) (pair (one first b)
    (pair (one second (one second b)) (pair a (pair q (one second c)))))
  eqIf (one first u) b (one p.verify input) .zero

def update : PR 3 :=
  let c : PR 3 := .proj 2
  let n : PR 3 := .proj 1
  let u := one first (one first c)
  let a := one first (one second u)
  one p.revise (pair (one first (one p.build n))
    (pair (one p.seed n) (pair (one second a) (one second c))))

def joint : Joint := ⟨p.check,p.build,.zero,p.update,p.valid⟩

theorem validIff (i n c : M) : at3 p.valid i n c = O ↔
    F (Joint.driver c) = at1 p.build n ∧ p.Good n (value c) (Joint.view c) (G c) := by
  by_cases h : F (Joint.driver c) = at1 p.build n
  · rw [and_iff_right h]
    unfold at3 valid
    rw [eqIfSame]
    · simp only [pra_eval]
      rfl
    · simp only [pra_eval]
      exact h
  · rw [iff_false_intro h,false_and]
    unfold at3 valid
    rw [eqIfDiff,Equations.zero]
    · exact iff_false_intro (fun e => Equations.nz _ e.symm)
    · simp only [pra_eval]
      exact h

theorem updateAt (i n c : M) :
    at3 p.update i n c = p.nextRow n (G (value c)) (G c) := by
  unfold update at3
  simp only [pra_eval]
  rfl

def privateCall (n a : M) :=
  P (ticketDispatch (p.width n) (p.root n) (F a) (tail (G a)) (head (G a)))

def publicCall (n a b : M) :=
  P (dispatch (F n) (p.width n) (F b) (tail (G b)) (head (G b))
    (emit (p.root n) (head (G a))))

def initialState : M := pairN dot (put 0 Z Z)

structure Transition (n : M) : Prop where
  grade : F (G (at1 p.build n)) = F n
  start : p.Good n initialState initialState Z
  active : ∀ a b z, p.Good n a b z → G a ≠ Z ∧ G b ≠ Z
  advance : ∀ a b z, p.Good n a b z →
    p.Good n (p.privateCall n a) (p.publicCall n a b) (p.nextRow n (G a) z)

theorem seedEq (n : M) (h : F (G (at1 p.build n)) = F n) :
    at1 p.build n = pairN (p.width n) (pairN (F n) (p.root n)) := by
  rw [root,width,← h,Specialize.decode,Specialize.decode]

theorem driverEq {n c : M}
    (grade : F (G (at1 p.build n)) = F n) (seed : F (Joint.driver c) = at1 p.build n)
    (live : G (value c) ≠ Z) :
    Joint.driver c = stream (p.width n) (F n) (p.root n)
      (F (value c)) (tail (G (value c))) (head (G (value c))) (G (G (Joint.driver c))) := by
  have replay : consN (head (G (value c))) (tail (G (value c))) = G (value c) := by
    rcases casesZS (G (value c)) with h|⟨k,h⟩
    · contradiction
    · rw [h,consN,head,tail,predS,Specialize.decode]
  rw [stream,← p.seedEq n grade,replay,Specialize.decode,← seed,value,
    Specialize.decode,Specialize.decode]

theorem localTransfer (n : M) (h : at1 p.check n = O → p.Transition n) : p.joint.Local n where
  grade e := (h e).grade
  start e := by
    have v := h e
    rw [Exec.startBefore p.joint _ _ _ _ (p.seedEq _ v.grade)]
    change at3 p.valid _ _ _ = O
    rw [validIff]
    simp only [Joint.driver,Joint.view,Joint.packet,before,stream,joint,at1,Equations.zero,
      value,fstPair,sndPair]
    exact ⟨(p.seedEq _ v.grade).symm,v.start⟩
  live _ _ e ok := ((h e).active _ _ _ ((p.validIff ..).mp ok).2).2
  step i c e ok := by
    have v := h e
    obtain ⟨eq,hg⟩ := (p.validIff ..).mp ok
    obtain ⟨r,s⟩ := v.active _ _ _ hg
    have dr := p.driverEq v.grade eq r
    change at3 p.valid _ _ _ = O
    rw [validIff]
    have dm := driverMove (p.width n) (F n) (p.root n)
      (F (value c)) (tail (G (value c))) (head (G (value c))) (G (G (Joint.driver c)))
    have em := nextDigit (p.width n) (F n) (p.root n)
      (F (value c)) (tail (G (value c))) (head (G (value c))) (G (G (Joint.driver c)))
    rw [← dr] at dm em
    simp only [Joint.tick,joint,p.updateAt,dm,em,publicStep s]
    have packetEq (a b z : M) :
        Joint.driver (Joint.packet a b z) = a ∧ Joint.view (Joint.packet a b z) = b ∧
        value (Joint.packet a b z) = F (G a) ∧ G (Joint.packet a b z) = z := by
      simp only [Joint.driver,Joint.view,value,Joint.packet,fstPair,sndPair,and_self]
    simp only [(packetEq _ _ _).1,(packetEq _ _ _).2.1,(packetEq _ _ _).2.2.1,
      (packetEq _ _ _).2.2.2,fstPair,sndPair]
    exact ⟨(p.seedEq _ v.grade).symm, v.advance _ _ _ hg⟩

/-- An all-model condition on the one-step data, not on the generated run.
    The update computes the next witness; no unbounded search appears. -/
def Adequate := ∀ (M : Type) [Ops M] [Model M], ∀ n : M, at1 p.check n = O → p.Transition n

theorem derive (h : p.Adequate) : Object.Derives Object.plain [] p.joint.conclusion :=
  p.joint.byModels fun M _ _ n => p.localTransfer n (h M n)

theorem deriveFixed (h : p.Adequate) (g : Nat) :
    Object.Derives Object.plain [] (p.joint.fixedConclusion g) :=
  p.joint.toFixed (p.derive h) g

#print axioms localTransfer
#print axioms derive
#print axioms deriveFixed
end Transfer
end Aperture.PRA
