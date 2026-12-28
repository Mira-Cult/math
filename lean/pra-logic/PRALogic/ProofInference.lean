import PRALogic.ProofReflection
import Lean.Elab.Tactic

/-! Infer finite propositional skeletons from an actual object sequent.
The elaborator proposes a recipe; all formula alignment, Boolean checking
and object-proof assembly are checked by Lean. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Automation

namespace Skeleton
variable {n : Nat}

def chain (ps : List (Skeleton n)) (q : Skeleton n) : Skeleton n :=
  ps.foldr Skeleton.imp q

theorem formChain (atoms : Fin n → Fm) (ps : List (Skeleton n)) (q : Skeleton n) :
    (chain ps q).form atoms = (ps.map (form atoms)).foldr Fm.imp (q.form atoms) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Fm.imp (p.form atoms) ((chain ps q).form atoms) =
      Fm.imp (p.form atoms) ((ps.map (form atoms)).foldr Fm.imp (q.form atoms))
    rw [ih]

theorem consume {A : Theory} {Γ : List Fm} (ps : List Fm) (q : Fm)
    (d : Derives A Γ (ps.foldr Fm.imp q))
    (h : ∀ p ∈ ps, Derives A Γ p) : Derives A Γ q := by
  induction ps with
  | nil => exact d
  | cons p ps ih =>
    exact ih (.impE d (h p (by simp)))
      (fun f hf => h f (List.mem_cons_of_mem _ hf))

/-- A finite list of premises is explicit. If the Boolean implication
checks, exactly these premises are generated as object sequents. -/
def conditionalRecipe (atoms : Fin n → Fm) (ps : List (Skeleton n))
    (q : Skeleton n) (Γ : List Fm) (ok : (chain ps q).check = true) :
    Recipe ⟨Γ,q.form atoms⟩ where
  obligations := ps.map fun p => ⟨Γ,p.form atoms⟩
  assemble A h := by
    have d := derive atoms (chain ps q) A Γ ok
    rw [formChain] at d
    exact consume _ _ d (fun p hp => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact h ⟨Γ,r.form atoms⟩ (List.mem_map.mpr ⟨r,hr,rfl⟩))

end Skeleton

namespace Infer
open Lean Meta Elab Tactic

/-- Meta-only tree. It is not trusted to assert a formula identity. -/
inductive Shape where
  | atom (i : Nat)
  | bot
  | imp (p q : Shape)

partial def reify (e : Expr) (atoms : Array Expr) : MetaM (Shape × Array Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``Fm.imp 2 then
    let args := e.getAppArgs
    let (p,atoms) ← reify args[0]! atoms
    let (q,atoms) ← reify args[1]! atoms
    return (.imp p q, atoms)
  if e.isConstOf ``Fm.bot then return (.bot,atoms)
  if let some i := atoms.findIdx? (· == e) then return (.atom i,atoms)
  return (.atom atoms.size, atoms.push e)

/-- Read the concrete prefix of the local context. An opaque tail is
allowed but is not assumed to contain anything. -/
partial def context (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    return args[1]! :: (← context args[2]!)
  else return []

def shapeSyntax (s : Shape) : TermElabM (TSyntax `term) := do
  match s with
  | .bot => `(Skeleton.bot)
  | .atom i => `(Skeleton.atom $(Syntax.mkNumLit (toString i)))
  | .imp p q => `(Skeleton.imp $(← shapeSyntax p) $(← shapeSyntax q))

def shapeListSyntax (ps : List Shape) : TermElabM (TSyntax `term) := do
  match ps with
  | [] => `([])
  | p::rest => `($(← shapeSyntax p) :: $(← shapeListSyntax rest))

def atomSyntax (atoms : List Expr) : TermElabM (TSyntax `term) := do
  match atoms with
  | [] => `(Fin.elim0)
  | a::as => `(Aperture.PRA.push $(← Term.exprToSyntax a) $(← atomSyntax as))

/-- Finite local propositional proof, inferred from the actual elaborated
goal. Unrecognized or non-tautological goals fail; no proof is synthesized
for arithmetic atoms. The ten-atom cap bounds checking work. -/
elab "pra_prop" : tactic => withMainContext do
  let g ← whnf (← getMainTarget)
  unless g.isAppOfArity ``Derives 3 do
    throwError "pra_prop expects a Derives goal"
  let args := g.getAppArgs
  let Γ := args[1]!
  let premises ← context Γ
  let (q,initial) ← reify args[2]! #[]
  let mut atoms := initial
  let mut ps : Array Shape := #[]
  for p in premises do
    let (r,a) ← reify p atoms
    ps := ps.push r
    atoms := a
  if atoms.size > 10 then throwError "pra_prop supports at most ten distinct atoms"
  let n := Syntax.mkNumLit (toString atoms.size)
  let av ← atomSyntax atoms.toList
  let qs ← shapeSyntax q
  let pp ← shapeListSyntax ps.toList
  let ctx ← Term.exprToSyntax Γ
  evalTactic (← `(tactic|
    (pra_recipe (Skeleton.conditionalRecipe
      ($av : Fin $n → Fm) ($pp) ($qs : Skeleton $n) $ctx (by decide))
     all_goals exact Derives.hyp (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))))

end Infer
end Aperture.PRA.Object.Automation
