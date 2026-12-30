import OriginalSeedRecoder.Transport.ZeroGoodModel
import OriginalSeedRecoder.Arithmetic.PRATransfer

/-!
A concrete arithmetic adapter for the two-closure row.  The two independent
inputs are (i) source certification and (ii) one-row typed preservation.
Neither input mentions descent, comparison, finite prefixes, or histories.
-/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge

namespace Passage

def verifier : PR 1 :=
  let γ := F sym
  let d := F (G sym)
  let root := F (G (G sym))
  let f := G (G (G sym))
  let a := F f
  let b := F (G f)
  let r := G (G f)
  goodN γ d root (F a) (G a) (F b) (G b) r

def package (check build seed next : PR 1) : Transfer :=
  ⟨check,build,seed,verifier,next⟩

variable {M : Type} [Ops M] [Model M]
variable {check build seed next : PR 1}

theorem goodIff (n a b r : M) :
    (package check build seed next).Good n a b r ↔
      Good (F n) (F (at1 build n)) (G (G (at1 build n))) (F a) (G a) (F b) (G b) r := by
  simp only [Transfer.Good,Transfer.packed,Transfer.width,Transfer.root,package,
    verifier,Good,omega_quote,sym,fstPair,sndPair]

def Seed (build seed : PR 1) (n : M) :=
  let b := at1 build n
  let root := G (G b)
  F (G b) = F n ∧
    Typed actual (F b) Z (consN token Z) root bot (at1 seed n) ∧
    BodyOK W (F n) root

def nextRow (next : PR 1) (d s k r : M) := at1 next (pairN d (pairN s (pairN k r)))

def Step (next : PR 1) (M : Type) [Ops M] :=
  ∀ {γ d root x k y j r s : M},
    Typed actual d Z (consN token Z) root bot s → BodyOK W γ root →
    Good γ d root x k y j r → Adv γ d root x k y j (nextRow next d s k r)

theorem transition {n : M} (h : Seed build seed n) (step : Step next M) :
    (package check build seed next).Transition n where
  grade := h.1
  start := by
    rw [goodIff,Transfer.initialState,fstPair,sndPair]
    exact Good.start _ _ _
  active a b z v := ((goodIff ..).mp v).active
  advance a b z v := by
    rw [goodIff]
    exact step h.2.1 h.2.2 ((goodIff ..).mp v)

def Source (check build seed : PR 1) :=
  ∀ (M : Type) [Ops M] [Model M], ∀ n : M, at1 check n = O → Seed build seed n

def Preservation (next : PR 1) := ∀ (M : Type) [Ops M] [Model M], Step next M

theorem sufficient (s : Source check build seed) (h : Preservation next) :
    (package check build seed next).Adequate :=
  fun M _ _ n a => transition (s M n a) (h M)

open Object
/-- The statement depends only on the source checker, numerical compiler
and the already fixed comparisons. No auxiliary row is an input to it. -/
def conclusion (check build : PR 1) := (package check build .zero .zero).joint.conclusion
def fixedConclusion (check build : PR 1) (g : Nat) :=
  (package check build .zero .zero).joint.fixedConclusion g

theorem derive (s : Source check build seed) (h : Preservation next) :
    Derives Object.plain [] (conclusion check build) :=
  Transfer.derive (package check build seed next) (sufficient s h)

theorem deriveFixed (s : Source check build seed) (h : Preservation next) (g : Nat) :
    Derives Object.plain [] (fixedConclusion check build g) :=
  Transfer.deriveFixed (package check build seed next) (sufficient s h) g

#print axioms transition
#print axioms derive
#print axioms deriveFixed
end Passage
end Aperture.PRA.Finite.Expr.Data
