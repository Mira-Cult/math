import OperationalCommon.WOInverse.StockSponsorLiveWOInverse
import OperationalCommon.WOEdits.StockSponsorLiveWOEdits


/-!
**Search terms** · whole Stock input without a PR parameter, exact
syntax round trip for the WO matrix, fail-closed recognition by
reprinting the entire conclusion, no search.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source

namespace Decode

def matrix? : Z3Source.Seq → Option Fm
  | ⟨[],[.all (.set .nat) (.imp _ (.ex .nat (.ex .nat (.ex .nat
      (.and _ (.and _ (.neg r)))))))]⟩ => some r
  | _ => none

theorem readback (p : PR 2) : matrix? ⟨[],[sentence p]⟩ = some (Formula.formula p) := rfl

theorem injective {p q : PR 2} (e : sentence p = sentence q) : p = q := by
  have h : some (Formula.formula p) = some (Formula.formula q) :=
    congrArg (fun a => matrix? ⟨[],[a]⟩) e
  simpa only [formula] using congrArg extract (Option.some.inj h)

/-- Parsing recovers a candidate, and Target.read? authenticates the
complete Stock conclusion with that particular printed representation. -/
def compile (k : Nat) (q : Pf) : Option (Target.Input k) := do
  let s ← infer (Ctx.empty k) q
  let r ← matrix? s
  Target.read? k (extract r) q

variable {k : Nat} {q : Pf} {p : PR 2}

theorem authentic {i : Target.Input k} (e : compile k q = some i) : i.proof = q := by
  unfold compile at e
  cases w : infer (Ctx.empty k) q with
  | none => rw [w] at e; contradiction
  | some s =>
    rw [w] at e
    change (matrix? s).bind (fun r => Target.read? k (extract r) q) = some i at e
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨r,_,a⟩ := e
    unfold Target.read? at a
    split at a
    · cases a; rfl
    · contradiction

theorem complete (i : Target.Input k) : compile k i.proof = some i := by
  unfold compile
  rw [i.checked]
  change (matrix? ⟨[],[sentence i.code]⟩).bind
    (fun r => Target.read? k (extract r) i.proof) = some i
  rw [readback,Option.bind_some]
  simp only [formula,Target.read?,dite_eq_left i.checked]

theorem exactInput :
    (∃ i : Target.Input k, compile k q = some i ∧ i.code = p) ↔
      infer (Ctx.empty k) q = some ⟨[],[sentence p]⟩ := by
  constructor
  · rintro ⟨i,a,rfl⟩
    rw [←authentic a]
    exact i.checked
  · intro e
    exact ⟨⟨p,q,e⟩,complete (k := k) ⟨p,q,e⟩,rfl⟩

/-- Same inferred sentence entails identical observations even when
the underlying proofs, grades and private implementations differ. -/
theorem canonical {l : Nat} (i : Target.Input k) (j : Target.Input l)
    (e : infer (Ctx.empty k) i.proof = infer (Ctx.empty l) j.proof) :
    Target.tree i false = Target.tree j false := by
  rw [i.checked,j.checked] at e
  have w : i.code = j.code := injective (List.cons.inj
    (congrArg Z3Source.Seq.suc (Option.some.inj e))).1
  apply Descent.determined
  intro r
  obtain ⟨m,a,u⟩ := Target.first i r
  obtain ⟨n,b,v⟩ := Target.first j r
  rw [w] at a
  rw [u,v,a.unique b]

#print axioms complete

end Decode

end StockSponsor.Live.WOEditor
