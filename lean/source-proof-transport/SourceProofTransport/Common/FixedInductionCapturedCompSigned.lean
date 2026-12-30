import SourceProofTransport.Common.FixedInductionCapturedCompSponsor

namespace Aperture.Tier.FixedInductionCapturedComp
open Z3Source
open Aperture.Pure.Oracle (Data Eval Run)
open Aperture.Pure (extend)
open Aperture.Tier.Source (Assignment PRel Family St Gd Bi Arr Frame Ready Atom)
open Aperture.Tier.Source.Comprehension
open Aperture.Descent (Stream)

def matrixView (g : Stream) (R : PRel) (v : Assignment) : Family 0 :=
  family g R v A .nat

/-- No logical witness is reconstructed from the shape of an erased
closure. Its semantic predicate is the exact compiled source matrix,
and each role's computed Data is matched by deterministic E evaluation. -/
structure View (g : Stream) (R : PRel) (v : Assignment) (i : Nat) : Prop where
  stable : St g R 0 (matrixView g R v) (heldSt i)
  good : Gd g R 0 (matrixView g R v) (heldGd i)
  spec : Source.sem g R (specFormula .nat A) (v.set 0 (matrixView g R v)) (heldCert i)
  methods : Bi g R (matrixView g R v i) (matrixView g R v i) (certPair i)
  inLaw : Arr g (Source.sem g R A (v.num i)) (matrixView g R v i) (twin i)
  outLaw : Arr g (matrixView g R v i) (Source.sem g R A (v.num i)) (twin i)
  member : matrixView g R v i oldEq
  result : Source.sem g R A (v.num i) oldEq

private theorem typedScope (g : Stream) (R : PRel) (v : Assignment) :
    Ready v g R compFrame outerEnv := by
  exact Source.pushReady
    (Source.pushReady (Source.readyStart 2) _ _) _ _

theorem exact_view (g : Stream) (R : PRel) (v : Assignment) (i : Nat) : View g R v i := by
  have typed := typedScope g R v
  have active := Source.pushReady typed Consumer (pointK i)
  have stableRun := introSound
    (t := .nat) (a := A) (by decide +kernel)
    (Source.stable Source.numeric (c.push .nat) A (by decide +kernel)) active
  obtain ⟨s,hs,st⟩ := stableRun
  have exactSt : s = heldSt i := hs.unique
    (show Run g (.run (.lam Source.Stabilize.join) (giveEnv i)) (heldSt i) from .lam)
  rw [exactSt] at st
  obtain ⟨d,hd,gd⟩ := Zero.sound st (giveEnv i)
  have exactGd : d = heldGd i :=
    hd.unique (show Run g (.run Zero.make (stEnv i)) (heldGd i) from
      .bind .lam (.call (.beta .lam)))
  rw [exactGd] at gd
  obtain ⟨s,hs,spec⟩ := attestsSound A .nat g R v (gdEnv i)
  have exactCert : s = heldCert i := hs.unique (show
    Run g (.run (attests .nat) (gdEnv i)) (heldCert i) from .lam)
  rw [exactCert] at spec
  have sameView : Source.EqSet g R 0 (matrixView g R v) (matrixView g R v) (heldCert i) :=
    (Source.Comprehension.law A g R v .nat) ▸ spec
  obtain ⟨p,hp,paired⟩ := sameView i
  have exactPair : p = certPair i := hp.unique ((methods i).cert.runOn g)
  rw [exactPair] at paired
  have eq : matrixView g R v i oldEq := by
    obtain ⟨x,hx,proof⟩ := Source.yesSound g R 0 e0
    have matchEq : x = oldEq := hx.unique (show Run g (.run Source.yes e0) oldEq from .lam)
    exact matchEq ▸ proof
  exact ⟨st,gd,spec,paired,fun x hx => ⟨x,.beta .ret,hx⟩,
    fun x hx => ⟨x,.beta .ret,hx⟩,eq,eq⟩

/-- A proof-level release borrows the logical view of the actual settled
generation. No new certificate is manufactured by the final role. -/
theorem selected_signed_return {g : Stream} {r : Sponsor.Ready g} {m : Sponsor.RoleKey}
    (p : Sponsor.Spent r m) (returns : m.role = .returned) (R : PRel) (v : Assignment) :
    View g R v m.generation ∧
    Eval (.run (.call 0 10) (pointBodyEnv m.generation)) (.leaf oldEq) ∧
    Eval (.run (.call 2 0) (extend oldEq (pointBodyEnv m.generation))) (.leaf oldEq) ∧
    Eval (.advance heldStep m.generation oldEq) (.leaf oldEq) := by
  have e : m.generation = r.i := congrArg Sponsor.RoleKey.generation p.exact
  refine ⟨exact_view g R v _,?_,?_,(Sponsor.returns_only_last p returns).2⟩
  · rw [e]
    exact p.actual.fields.useIn
  · rw [e]
    exact p.actual.fields.useOut

#print axioms exact_view
#print axioms selected_signed_return

end Aperture.Tier.FixedInductionCapturedComp
