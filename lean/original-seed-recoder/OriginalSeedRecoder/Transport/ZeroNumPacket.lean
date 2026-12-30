import OriginalSeedRecoder.Transport.ZeroNumArithmetic
import OriginalSeedRecoder.Transport.ZeroNumPrint
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

/-! Entire numerical elaboration is a single PR symbol. For multiplication
the right operand changes both its scope and its context. No output of
the left subproof is required to calculate the right-hand parameters. -/

namespace NumberFold
def env (v e g n : M) := pairN v (pairN e (pairN g n))
def taller (e g x : M) := consN (wk (numeral (num e x))) (weak g)
def weight (x : M) := cond (F x) Z x

def leftArg (u : M) :=
  let x := F u
  pairN (eqv (F x) (lit 2) (G x) (F (G x))) (G u)
def rightArg (u : M) :=
  let x := F u
  let v := F (G u)
  let e := F (G (G u))
  let g := F (G (G (G u)))
  let n := G (G (G (G u)))
  pairN (G (G x)) (eqv (F x) (lit 4) (env v (wkScope e) (taller e g (F (G x))) n) (G u))

def leafArg (u : M) :=
  let x := F u
  let g := F (G (G (G u)))
  let n := G (G (G (G u)))
  fetchAt g (slot (G x) n)

def mix (t b v e l r : M) :=
  let i := num e (F b)
  let j := num e (G b)
  eqv t O zPack (eqv t (lit 2) (risePack (num e b) l)
    (eqv t (lit 3) (plusPack v i j l r) (timesPack v i j l r)))

def join (u : M) :=
  let t := F (F (F u))
  let b := G (F (F u))
  let v := F (G (F u))
  let e := F (G (G (F u)))
  mix t b v e (F (G u)) (G (G u))

def loop : Fold where
  rank := weight (F sym)
  base := leafArg sym
  left := leftArg sym
  right := rightArg sym
  combine := join sym

theorem weightLe (x : M) : weight x ≤ₚ x := by
  rw [weight]
  by_cases h : F x = Z
  · rw [h,condZ];exact leZ _
  · rw [condNZ h];exact leR _

theorem lower (u : M) (h : weight (F u) ≠ Z) :
    G (F u) <ₚ weight (F u) := by
  have v : F (F u) ≠ Z := fun e => h (by rw [weight,e,condZ])
  rw [weight,condNZ v]
  apply Printer.strictData
  rw [← pos v];exact leSucc (leZ _)

theorem loopGood : loop.Good M := by
  intro u h
  simp only [Fold.weight,loop,leftArg,rightArg,env,taller,weight,weak,omega_quote,fstPair] at *
  have k := lower u h
  refine ⟨leTrans (leSucc (weightLe _)) ?_,leTrans (leSucc (weightLe _)) ?_⟩
  · by_cases e : F (F u) = lit 2
    · rw [eqvHit _ _ e];exact k
    · rw [eqvMiss _ _ e];exact leTrans (leSucc (Printer.fieldL _)) k
  · exact leTrans (leSucc (Printer.fieldR _)) k

end NumberFold
open NumberFold (env taller loop loopGood)
def numPacket (v e g n x : M) := at1 loop.term (pairN x (env v e g n))

@[omega_quote] theorem qNumPacket (v e g n x : PR 1) (u : M) :
    at1 (numPacket v e g n x) u = numPacket (at1 v u) (at1 e u) (at1 g u)
      (at1 n u) (at1 x u) := by
  simp only [numPacket,env,omega_quote]

namespace NumberFold
variable (v e g n i : M)
theorem var : numPacket v e g n (pairN Z i) = fetchAt g (slot i n) := by
  rw [numPacket,Fold.leaf _ (by simp only [Fold.weight,loop,weight,omega_quote,fstPair,condZ])]
  simp only [loop,leafArg,env,omega_quote,fstPair,sndPair]

theorem node {t : M} (h : t ≠ Z) :
    numPacket v e g n (pairN t i) =
      mix t i v e (numPacket v e g n (eqv t (lit 2) i (F i)))
      (at1 loop.term (pairN (G i) (eqv t (lit 4)
        (env v (wkScope e) (taller e g (F i)) n) (env v e g n)))) := by
  rw [numPacket,Fold.node _ loopGood (by
    simp only [Fold.weight,loop,weight,omega_quote,fstPair,condNZ h]
    exact fun e => noSuccZ i (e ▸ Checker.positiveData h i))]
  simp only [Binary.merge,loop,leftArg,rightArg,join,mix,env,taller,weak,numPacket,
    omega_quote,fstPair,sndPair]

theorem zero : numPacket v e g n (pairN O i) = zPack := by
  rw [node v e g n i (show (O:M) ≠ Z from Equations.nz _),mix,eqvHit _ _ rfl]

theorem succ : numPacket v e g n (pairN (lit 2) i) =
    risePack (num e i) (numPacket v e g n i) := by
  rw [node v e g n i twoPositive,mix,eqvMiss _ _ twoNotOne,eqvHit _ _ rfl,eqvHit _ _ rfl]

theorem plus : numPacket v e g n (pairN (lit 3) i) =
    plusPack v (num e (F i)) (num e (G i)) (numPacket v e g n (F i)) (numPacket v e g n (G i)) := by
  rw [node v e g n i (Checker.rootPositive (show 1 ≤ 3 by decide)),mix,
    eqvMiss _ _ (show (lit 3:M) ≠ O from (ltNe (Exec.ltLit (show 1 < 3 by decide))).symm),
    eqvMiss _ _ (ltNe (Exec.ltLit (show 2 < 3 by decide))).symm,eqvHit _ _ rfl,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 2 < 3 by decide))).symm,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 3 < 4 by decide)))]
  rfl

theorem times : numPacket v e g n (pairN (lit 4) i) =
    timesPack v (num e (F i)) (num e (G i)) (numPacket v e g n (F i))
      (numPacket v (wkScope e) (taller e g (F i)) n (G i)) := by
  rw [node v e g n i (Checker.rootPositive (show 1 ≤ 4 by decide)),mix,
    eqvMiss _ _ (show (lit 4:M) ≠ O from (ltNe (Exec.ltLit (show 1 < 4 by decide))).symm),
    eqvMiss _ _ (ltNe (Exec.ltLit (show 2 < 4 by decide))).symm,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 3 < 4 by decide))).symm,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 2 < 4 by decide))).symm,eqvHit _ _ rfl]
  rfl

#print axioms var
#print axioms times
end NumberFold
end Aperture.PRA.Finite.Expr.Plain
