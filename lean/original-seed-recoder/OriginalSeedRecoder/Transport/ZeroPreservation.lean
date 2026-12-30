import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroReady
import OriginalSeedRecoder.Transport.ZeroBuild
import OriginalSeedRecoder.Transport.ZeroTransfer

/-! One primitive recursive update valid for arbitrary nonstandard
grade, width, height, and certificate. No bound on these parameters,
no well-foundedness postulate and no descent hypothesis appear in
the proof of preservation. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (put dot)

def launchNext (d seed : M) :=
  building bot (consN token Z) seed
    (consCert (protectedCert d tokenCert) nilCert) Z
def nextRows (d seed k r : M) :=
  let f := tail r
  cond r (launchNext d seed)
    (cond (head r)
      (buildNext d (dOf f) (namesOf f) (typesOf f) (ticketOf f) (outOf f))
      (readyNext d k (typesOf f) (outOf f)))


declare_model_quote qZNextRows for nextRows [a, b, c, d] unfolding [nextRows, launchNext]

variable {γ d root x k y j t g u e s p l m c r seed : M}

theorem onLaunch (pr : Typed actual d Z (consN token Z) root bot seed) (ok : BodyOK W γ root) :
    Adv γ d root dot (put 0 Z Z) dot (put 0 Z Z) (launchNext d seed) := by
  have env := Entries.cons (Holds.dot γ d).install (Entries.nil actual W γ d)
  exact advances (Exec.launchBody (d:=d) γ root dot Z dot Z Z Z rfl)
    (Good.build dot dot root pr ok env Kont.done)

theorem Good.step (pr : Typed actual d Z (consN token Z) root bot seed) (ok : BodyOK W γ root)
    (v : Good γ d root x k y j r) : Adv γ d root x k y j (nextRows d seed k r) := by
  cases v.view with
  | initial =>
    rw [nextRows,condZ]
    exact onLaunch pr ok
  | build term wb env kn =>
    have pos (o f : M) : (consN o f : M) ≠ Z := Equations.nz _
    simp only [nextRows,building,condNZ (pos _ _),headCons,tailCons,condZ,
      scope,dOf,namesOf,typesOf,ticketOf,outOf,fstPair,sndPair]
    exact onBuild root _ _ term wb env kn
  | value val kn =>
    have pos (o f : M) : (consN o f : M) ≠ Z := Equations.nz _
    simp only [nextRows,Data.ready,condNZ (pos _ _),headCons,tailCons,condNZ (show (O : M) ≠ Z from Equations.nz _),
      scope,typesOf,outOf,fstPair,sndPair]
    exact onReady root val kn

def updateCode : PR 1 := nextRows (F sym) (F (G sym)) (F (G (G sym))) (G (G (G sym)))

theorem updateEq (d seed k r : M) :
    Passage.nextRow updateCode d seed k r = nextRows d seed k r := by
  simp only [Passage.nextRow,updateCode,omega_quote,sym,fstPair,sndPair]

theorem preserved : Passage.Preservation updateCode := by
  intro M _ _ γ d root x k y j r s pr ok v
  rw [updateEq]
  exact Good.step pr ok v

open Object
variable {check build seedCode : PR 1}

theorem descentFromSource (src : Passage.Source check build seedCode) :
    Derives Object.plain [] (Passage.conclusion check build) :=
  Passage.derive src preserved

theorem fixedFromSource (src : Passage.Source check build seedCode) (g : Nat) :
    Derives Object.plain [] (Passage.fixedConclusion check build g) :=
  Passage.deriveFixed src preserved g

theorem secondOrderFromSource (src : Passage.Source check build seedCode) :
    Derives Object.plain [] (Passage.fixedConclusion check build 0) :=
  fixedFromSource src 0

#print axioms Good.step
#print axioms preserved
#print axioms descentFromSource
#print axioms secondOrderFromSource
end Aperture.PRA.Finite.Expr.Data
