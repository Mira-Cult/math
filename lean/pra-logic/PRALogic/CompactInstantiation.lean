import PRALogic.Compact
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.PRA.Object.Certificates.Compact

/-! Generic compact proof-table substitution, directly on rule/reference
rows. A proof with induction can be instantiated only when the substitution
maps its distinguished eigenvariable to a variable and the resulting
freshness/child equations are accepted by the checker. -/
def substRule (σ : Nat→Tm) : Rule→Option Rule
  | .hyp g p => some (.hyp (g.map (Fm.sub σ)) (p.sub σ))
  | .weaken g d p=>some (.weaken (g.map (Fm.sub σ)) (d.map (Fm.sub σ)) (p.sub σ))
  | .refl g t=>some (.refl (g.map (Fm.sub σ)) (t.sub σ))
  | .symm g t u=>some (.symm (g.map (Fm.sub σ)) (t.sub σ) (u.sub σ))
  | .trans g t u v=>some (.trans (g.map (Fm.sub σ)) (t.sub σ) (u.sub σ) (v.sub σ))
  | .cong g f v w=>some (.cong (g.map (Fm.sub σ)) f (fun i=>(v i).sub σ) (fun i=>(w i).sub σ))
  | .nz g t=>some (.nz (g.map (Fm.sub σ)) (t.sub σ))
  | .inj g t u=>some (.inj (g.map (Fm.sub σ)) (t.sub σ) (u.sub σ))
  | .zero g v=>some (.zero (g.map (Fm.sub σ)) (fun i=>(v i).sub σ))
  | .proj g i v=>some (.proj (g.map (Fm.sub σ)) i (fun j=>(v j).sub σ))
  | .comp g f as v=>some (.comp (g.map (Fm.sub σ)) f as (fun i=>(v i).sub σ))
  | .recZ g b r v=>some (.recZ (g.map (Fm.sub σ)) b r (fun i=>(v i).sub σ))
  | .recS g b r t v=>some (.recS (g.map (Fm.sub σ)) b r (t.sub σ) (fun i=>(v i).sub σ))
  | .falseE g p=>some (.falseE (g.map (Fm.sub σ)) (p.sub σ))
  | .impI g p q=>some (.impI (g.map (Fm.sub σ)) (p.sub σ) (q.sub σ))
  | .impE g p q=>some (.impE (g.map (Fm.sub σ)) (p.sub σ) (q.sub σ))
  | .classical g p=>some (.classical (g.map (Fm.sub σ)) (p.sub σ))
  | .induction g p t k=>match σ k with
    | .var j=>some (.induction (g.map (Fm.sub σ))
      (p.sub (extend (.var 0) (fun i=>(σ i).sub (fun j=>.var (j+1))))) (t.sub σ) j)
    | _=>none

def importRows (σ : Nat→Tm) (rs : List Row) (prior : Array Nat) : Builder (Option (Array Nat)) := do
  match rs with
  | []=>pure (some prior)
  | r::rs=>
    match substRule σ r.rule,r.refs.mapM (fun i=>prior[i]?) with
    | some r',some refs=>
      let i←emitRow r' refs
      importRows σ rs (prior.push i)
    | _,_=>pure none

def argSubstitution (args : List Tm) (i : Nat) : Tm :=
  if i<args.length then args[i]?.getD (.var i)
  else .var (i+1+args.foldl (fun n t=>max n t.bound) 0)

def instantiateRoot (t : PackedTable) (args : List Tm) : Builder (Option Nat) := do
  match t.decode with
  | none=>pure none
  | some (rs,_) =>
    match ←importRows (argSubstitution args) rs #[] with
    | none=>pure none
    | some ids=>pure ids[t.root]?

/-- All successful instantiations derive the independently requested target.
The local checker, not an unchecked syntactic substitution assumption,
certifies the dependent freshness and original-rule obligations. -/
def instantiateChecked {j : Judgment} (p : CheckedPacked j) (args : List Tm)
    (target : Judgment) : Option (CheckedPacked target) :=
  compileBuilder (do
    match ←instantiateRoot p.table args with
    | none=>emitRow (.trans [] .zero .zero .zero) []
    | some r=>pure r) target

theorem instantiateSound {j target : Judgment} (p : CheckedPacked j) (args : List Tm)
    (q : CheckedPacked target) (_h : instantiateChecked p args target=some q) :
    target.derivable := q.derives

end Aperture.PRA.Object.Certificates.Compact
