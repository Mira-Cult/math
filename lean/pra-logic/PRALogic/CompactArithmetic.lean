import PRALogic.CompactReduction
import PRALogic.CompactInstantiation

/-! Portable proof producers for the elementary addition laws, shared by
any frontend. The proofs use the original computation and induction rules;
each instantiated table is checked independently against its exact target. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Object.Certificates.Compact
open Aperture.Code

def sumT (a b : Tm) : Tm := .two plus b a

def leftZeroFormula (x : Tm) : Fm := .eq (sumT .zero x) x
def leftSuccFormula (x y : Tm) : Fm := .eq (sumT x.succ y) (sumT x y).succ
def addCommFormula (x y : Tm) : Fm := .eq (sumT x y) (sumT y x)
def addAssocFormula (x y z : Tm) : Fm := .eq (sumT (sumT x y) z) (sumT x (sumT y z))

def leftZeroTable : PackedTable :=
  produce (computeInduction [] 24 (leftZeroFormula (.var 0)) (.var 0))
    ⟨[],leftZeroFormula (.var 0)⟩

def leftSuccTable : PackedTable :=
  produce (computeInduction [] 24 (leftSuccFormula (.var 1) (.var 0)) (.var 1))
    ⟨[],leftSuccFormula (.var 0) (.var 1)⟩

def addAssocTable : PackedTable :=
  produce (computeInduction [] 24 (addAssocFormula (.var 1) (.var 2) (.var 0)) (.var 2))
    ⟨[],addAssocFormula (.var 0) (.var 1) (.var 2)⟩

/-- Import the reusable closed arithmetic table, then weaken to the
current explicit premise roster. Invalid substitution is rejected by
the original compact checker instead of manufacturing a proof. -/
def arithmeticFromTable (Γ : List Fm) (t : PackedTable) (args : List Tm) (p : Fm) : Builder Nat := do
  match ←instantiateRoot t args with
  | some i=>if Γ.isEmpty then pure i else emitRow (.weaken [] Γ p) [i]
  | none=>emitRow (.trans Γ .zero .zero .zero) []

/-- Discharge a reusable proved equation by implication introduction and
elimination in the original calculus. The body has context p :: Γ. -/
def useLemma (Γ : List Fm) (p q : Fm) (lemma body : Builder Nat) : Builder Nat := do
  let a←lemma
  let b←body
  let c←emitRow (.impI Γ p q) [b]
  emitRow (.impE Γ p q) [c,a]

def commBuilder : Builder Nat := do
  let x : Tm := .var 0
  let p := addCommFormula (.var 1) (.var 0)
  let k := cut [] p
  let i : Tm := .var k
  let zeroP := leftZeroFormula x
  let zeroQ := p.plug .zero
  let base ← useLemma [] zeroP zeroQ
    (arithmeticFromTable [] leftZeroTable [x] zeroP)
    (proveEquation [zeroP] 24 zeroQ)
  let ih := p.plug i
  let stepP := leftSuccFormula i x
  let stepQ := p.plug i.succ
  let step ← useLemma [ih] stepP stepQ
    (arithmeticFromTable [ih] leftSuccTable [i,x] stepP)
    (proveEquation [stepP,ih] 24 stepQ)
  emitRow (.induction [] p (.var 1) k) [base,step]

def addCommTable : PackedTable :=
  produce commBuilder ⟨[],addCommFormula (.var 0) (.var 1)⟩

end Aperture.PRA.Object.Certificates.Compact
