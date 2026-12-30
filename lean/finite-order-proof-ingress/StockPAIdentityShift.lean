import StockPAOuterShift
import SourceProofTransport.Source.StockCanonicalSpec

/-! Exact canonical identity label alignment, a shared subordinate
subrecipe of all symbolic PA payload quotes. -/
namespace StockPAIdentityShift
open Z3Source RichGentzen RichGentzen.Signed StockScopeFieldShift StockPAOuterShift
open StockGroundTarget (ClosedAt)

open Lean in
local macro "idGoImpl" : term =>
  StockCanonicalSpec.internalIdent `idGo

open Lean Parser.Tactic in
local macro "idGoSimp" : tactic => do
  let x ← StockCanonicalSpec.internalIdent `idGo
  `(tactic| simp only [$x:ident, shift, tree, line, ← StockScopeFieldShift.close])

theorem environment (n : Nat) (u : E) (ρ : Nat → E) :
    E.cons (shift n u) (shift n ∘ ρ) = shift n ∘ E.cons u ρ := by
  funext t
  cases t <;> rfl

theorem loop (n : Nat) (a : E) (ρ : Nat → E) (C D : Br) (ctx : Aligned n C D) :
    idGoImpl (shift n a) (shift n ∘ ρ) C = tree n (idGoImpl a ρ D) := by
  induction a generalizing ρ C D with
  | slot i | p i j | zero | succ _ _ | add _ _ _ _ | mul _ _ _ _ | abs _ _ _ | bot =>
    idGoSimp
  | eq a b _ _ | ap a b _ _ => idGoSimp
  | neg a ih =>
    idGoSimp
    rw [ih _ _ _ (alignPos (alignNeg ctx _) _)]
  | conj a b il ir =>
    idGoSimp
    have roof := alignPos (alignPos ctx (E.close ρ 0 b)) (E.close ρ 0 a)
    rw [il _ _ _ (alignNeg roof _), ir _ _ _ (alignNeg roof _)]
  | all s a ih =>
    let A := E.close ρ 1 a
    let u := E.p s (bound D)
    have same := freshMatch ctx s
    have label : bound C = n+bound D := ctx
    have roof := alignPos (alignNeg ctx (E.plug u 0 A)) (E.plug u 0 A)
    have next := ih (E.cons u ρ) _ _ roof
    idGoSimp
    rw [same,label,← StockScopeFieldShift.plug,environment]
    rw [next]
    rfl

def Agree (r : Nat) (ρ σ : Nat → E) : Prop := ∀ j, j < r → ρ j = σ j

theorem underCons {r : Nat} {ρ σ : Nat → E} (a : E) (ok : Agree r ρ σ) :
    Agree (r+1) (E.cons a ρ) (E.cons a σ) := by
  intro j h
  cases j with
  | zero => rfl
  | succ j =>
    change ρ j = σ j
    exact ok j (by omega)

theorem closeAgree {r : Nat} {ρ σ : Nat → E} (ok : Agree r ρ σ)
    (a : E) (d : Nat) (closed : ClosedAt (r+d) a) :
    E.close ρ d a = E.close σ d a := by
  induction a generalizing d with
  | slot j =>
    simp only [E.close]
    split
    · rfl
    · rename_i g
      have before : j < r+d := closed
      exact ok _ (by omega)
  | p | bot | zero => rfl
  | succ a ih | neg a ih => simp only [E.close,ih _ closed]
  | abs s a ih | all s a ih =>
    have h : ClosedAt (r+(d+1)) a := by exact closed
    simp only [E.close,ih _ h]
  | add a b il ir | mul a b il ir | eq a b il ir | ap a b il ir | conj a b il ir =>
    obtain ⟨l,right⟩ := closed
    simp only [E.close,il _ l,ir _ right]

theorem inertEnvironment (a : E) {r : Nat} {ρ σ : Nat → E}
    (ok : Agree r ρ σ) (closed : ClosedAt r a) (C : Br) :
    idGoImpl a ρ C = idGoImpl a σ C := by
  induction a generalizing ρ σ C r with
  | slot i | p i j | zero | succ _ _ | add _ _ _ _ | mul _ _ _ _ | abs _ _ _ | bot => idGoSimp
  | eq a b _ _ | ap a b _ _ =>
    obtain ⟨l,right⟩ := closed
    idGoSimp
    rw [closeAgree ok a 0 l,closeAgree ok b 0 right]
  | neg a ih =>
    idGoSimp
    rw [closeAgree ok a 0 closed,ih ok closed]
  | conj a b il ir =>
    obtain ⟨l,right⟩ := closed
    idGoSimp
    rw [closeAgree ok a 0 l,closeAgree ok b 0 right,il ok l,ir ok right]
  | all s a ih =>
    idGoSimp
    rw [closeAgree ok a 1 closed,ih (underCons _ ok) closed]

theorem preserveClosed (n r : Nat) (a : E) (closed : ClosedAt r a) :
    ClosedAt r (shift n a) := by
  induction a generalizing r <;> simp_all [ClosedAt,shift]

open Lean in
local macro "seedImpl" : term =>
  StockCanonicalSpec.internalIdent `seed

theorem identity (n : Nat) (a : E) (C D : Br) (ctx : Aligned n C D)
    (closed : ClosedAt 0 a) :
    StockCanonicalSpec.identity (shift n a) C = tree n (StockCanonicalSpec.identity a D) := by
  have agree : Agree 0 seedImpl (shift n ∘ seedImpl) :=
    fun j h => False.elim (Nat.not_lt_zero j h)
  exact (inertEnvironment (shift n a) agree (preserveClosed n 0 a closed) C).trans
    (loop n a seedImpl C D ctx)

#print axioms loop
#print axioms identity
end StockPAIdentityShift
