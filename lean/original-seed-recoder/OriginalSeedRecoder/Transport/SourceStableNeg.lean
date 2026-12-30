import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePASucc
import OriginalSeedRecoder.Transport.SourceAlgebra

/-! Stability without assuming a universal double-negation eliminator.
    These base cases require neat labels but may capture non-mobile ones. -/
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


def Room (a d : M) := S (S (S (height a))) ≤ₚ d
theorem Room.fromAdd (k : height a ⊕ₚ lit 6 ≤ₚ d) : Room a d := by
  have t := leTrans (leAddLeft (height a) (Exec.ltLit (show 2 < 6 by decide))) k
  simp only [lit,addS,addZ] at t;exact t
theorem Room.wk (k : Room a d) (u : valid a) : Room (Expr.wk a) d := by
  unfold Room;rw [hWk u];exact k
theorem Room.mono (k : Room b d) (h : height a ≤ₚ height b) : Room a d :=
  leTrans (leSucc (leSucc (leSucc h))) k
theorem Room.full (k : Room a d) (u : valid a) : height (arr (double a) a) ≤ₚ d := by
  rw [hArr (vDouble u) u,hDouble u,supLeft (leTrans (leStep _) (leStep _))]
  exact k
theorem Room.plain (k : Room a d) : height a ≤ₚ d :=
  leTrans (leStep _) (leTrans (leStep _) (leTrans (leStep _) k))
theorem Room.first (k : Room a d) : S (height a) ≤ₚ d :=
  leTrans (leStep _) (leTrans (leStep _) k)
theorem Room.sec (k : Room a d) : S (S (height a)) ≤ₚ d := leTrans (leStep _) k
theorem Room.prefix (k : Room (neg a) d) (u : valid a) : Room a d :=
  k.mono (by rw [hNeg u];exact leStep _)
theorem Room.left (k : Room (arr a b) d) (u : valid a) (w : valid b) : Room a d :=
  k.mono (by rw [hArr u w];exact leTrans (supLe.mp (leR _)).1 (leStep _))
theorem Room.right (k : Room (arr a b) d) (u : valid a) (w : valid b) : Room b d :=
  k.mono (by rw [hArr u w];exact leTrans (supLe.mp (leR _)).2 (leStep _))

theorem topD (a g : M) :
    Proves B v d D (plus g (double a)) (last (wk (double a))) (varN Z) (double (wk a)) := by
  rw [← wkDouble];exact newest ..

theorem topNeg (a g : M) :
    Proves B v d D (plus g (neg a)) (last (wk (neg a))) (varN Z) (neg (wk a)) := by
  rw [← wkNeg];exact newest ..

def botCert : M := lamAt (double bot) <|
  appAt (last (wk (double bot))) (lamAt bot (last (wk bot)))

theorem botT (n : Neat g) (k : Room bot d) :
    Proves B v d D g botCert stabR (arr (double bot) bot) := by
  have y : height (neg (bot : M)) ≤ₚ d := by rw [hNeg vBot];exact k.first
  have z : Proves B v d (consN O D) (plus g (double bot)) (last (wk (double bot)))
      (varN Z) (double bot) := by
    have r := topD (B:=B) (v:=v) (d:=d) (D:=consN O D) bot g
    rw [wkBot] at r;exact r
  have idn : Proves B v d (consN O D) (plus g (double bot)) (lamAt bot (last (wk bot)))
      ident (neg bot) := Proves.lam (a:=bot) (b:=bot) (newest _ _) (plusNeat ..) vBot vBot y
  exact abstractNeg (z.app idn (nNeg normalBot) normalBot) n (vDouble vBot) (k.full vBot)

def negCore (a : M) := appAt (last (wk (neg (wk (wk a))))) (prev (wk (wk (wk a))))
def negCert (a : M) := lamAt (double (neg a)) <| lamAt (wk a) <|
  appAt (prev (wk (wk (double (neg a))))) (lamAt (neg (wk (wk a))) (negCore a))

theorem absCore (a : M) :
    Proves B v d D (plus (plus g (wk a)) (neg (wk (wk a)))) (negCore a)
      (feedN (varN Z) (varN O)) bot := by
  have m : Proves B v d D (plus (plus g (wk a)) (neg (wk (wk a))))
      (last (wk (neg (wk (wk a))))) (varN Z) (neg (wk (wk (wk a)))) := by
    rw [←wkNeg (wk (wk a))];exact newest ..
  exact m.app (previous ..) (machine.normalShift ..) normalBot

theorem negT (n : Neat g) (u : valid a) (k : Room (neg a) d) :
    Proves B v d D g (negCert a) stabNeg (arr (double (neg a)) (neg a)) := by
  have c := k.prefix u
  have h := c.wk u
  have j := h.wk (vWk u)
  have l : height (neg (wk a)) ≤ₚ d := by rw [hNeg (vWk u)];exact h.first
  have o : height (double (wk (wk a))) ≤ₚ d := by rw [hDouble (vWk (vWk u))];exact j.sec
  have p : Proves B v d (consN O (consN O D)) (plus (plus g (double (neg a))) (wk a))
      (prev (wk (wk (double (neg a))))) (varN O) (double (neg (wk (wk a)))) := by
    rw [← wkNeg (wk a),← wkNeg a,← wkDouble,← wkDouble]
    exact previous ..
  apply Proves.lam (a:=double (neg a)) (b:=neg a) _ n (vDouble (vNeg u)) (vNeg u) (k.full (vNeg u))
  change Proves _ _ _ _ _ _ _ (wk (neg a))
  rw [wkNeg a]
  apply abstractNeg _ (plusNeat ..) (vWk u) l
  exact p.app (abstractNeg (absCore _) (plusNeat ..) (vNeg (vWk (vWk u))) o)
    (nDouble (machine.normalShift ..)) normalBot
declare_model_quote qbotCert for botCert [] at z
declare_model_quote qnegCore for negCore [a] at z
declare_model_quote qnegCert for negCert [a] at z

#print axioms botT
#print axioms negT
end Stable
end Aperture.PRA.Finite.Expr.Plain
