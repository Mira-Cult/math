import PRALogic.Compact
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.PRA.Object.Certificates.Compact

/-- Select exactly the original local PR computation rule, if its
syntactic redex is exposed. -/
def computationRule (g : List Fm) : Tm→Option Rule
  | .var _=>none
  | .op .zero v=>some (.zero g v)
  | .op .succ _=>none
  | .op (.proj i) v=>some (.proj g i v)
  | .op (.comp f as) v=>some (.comp g f as v)
  | .op (.recN b s) v=>
    let n:=v 0
    let rest:=fun i=>v i.succ
    if tmEq n .zero then some (.recZ g b s rest)
    else match n with
    | .op .succ a=>some (.recS g b s (a 0) rest)
    | _=>none

/-- Apply an actual equality premise in its stored direction. -/
def hypothesisRule (g : List Fm) (t : Tm) : Option Rule :=
  (g.find? fun p=>match p with
    | .eq a _=>tmEq a t
    | _=>false).map (.hyp g)

/-- Bounded deterministic rewriting with a compact proof row for every
actual computation. This is not a semantic evaluator or a proof-search
oracle. It only exposes the original PR constructor equations. -/
def reduceTerm (g : List Fm) : Nat→Tm→Builder (Tm×Nat)
  | 0,t=>do pure (t,←emitRow (.refl g t) [])
  | fuel+1,t=>do
    let (u,p)←match t with
      | .var _=>do pure (t,←emitRow (.refl g t) [])
      | @Tm.op n f ts=>do
        let values ← (List.ofFn fun i=>reduceTerm g fuel (ts i)).mapM id
        let us : Fin n→Tm:=fun i=>(values[i.val]?.getD (ts i,0)).1
        let rs:=values.map Prod.snd
        let q←emitRow (.cong g f ts us) rs
        pure (.op f us,q)
    match (hypothesisRule g u).orElse (fun _=>computationRule g u) with
    | none=>pure (u,p)
    | some r=>match r.conclusion.conclusion with
      | .eq _ v=>
        if tmEq u v then pure (u,p) else do
          let q←emitRow r []
          let p'←emitRow (.trans g t u v) [p,q]
          let (w,r')←reduceTerm g fuel v
          let q'←emitRow (.trans g t v w) [p',r']
          pure (w,q')
      | _=>pure (u,p)

def proveComputation (g : List Fm) (fuel : Nat) (t u : Tm) : Builder Nat := do
  let (a,p)←reduceTerm g fuel t
  let (b,q)←reduceTerm g fuel u
  let r←emitRow (.symm g u b) [q]
  if tmEq a b then emitRow (.trans g t a u) [p,r]
  else emitRow (.trans g t a u) []

end Aperture.PRA.Object.Certificates.Compact


namespace Aperture.PRA.Object.Certificates.Compact
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.PRA.Object.Certificates.Compact

def proveEquation (g : List Fm) (fuel : Nat) : Fm→Builder Nat
  | .eq a b=>proveComputation g fuel a b
  | _=>emitRow (.trans g .zero .zero .zero) []

/-- Compile a QF equational induction by the actual induction rule.
The local equality rewriter must prove both the original zero and successor
premises; failure is rejected by the compact checker. -/
def computeInduction (g : List Fm) (fuel : Nat) (p : Fm) (t : Tm) : Builder Nat := do
  let k:=cut g p
  let base←proveEquation g fuel (p.plug .zero)
  let step←proveEquation (p.plug (.var k)::g) fuel (p.plug (.succ (.var k)))
  emitRow (.induction g p t k) [base,step]

end Aperture.PRA.Object.Certificates.Compact
