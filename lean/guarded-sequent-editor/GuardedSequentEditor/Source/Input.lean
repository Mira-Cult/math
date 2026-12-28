import GuardedSequentEditor.Occurrence.ScopedRoute

/-! Exact record and source-only declarations extracted from the historical
StockSponsorLiveGentzenStock.lean at a3749e. The historical handle, result,
wallet, and selected controller are deliberately not imported here. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen Signed
open StockTheoryLeafEnvelope (Root)

structure Input (k : Nat) where
  level : 1 < k
  root : Root
  len : root.context.length = k
  sequent : Z3Source.Seq
  ok : infer root.context root.original = some sequent

variable {k : Nat}
namespace Input

theorem high (i : Input k) : 1 < i.root.context.length := i.len.symm ▸ i.level

def goal (i : Input k) := translate i.root.context i.sequent

def closedInput (g : 1 < k) (a : Fm) (q : Pf)
    (w : infer (Ctx.empty k) q = some ⟨[],[a]⟩) : Input k :=
  ⟨g,⟨Ctx.empty k,q⟩,by simp [Ctx.empty],⟨[],[a]⟩,w⟩

theorem closed_goal (g : 1 < k) (a : Fm) (q : Pf)
    (w : infer (Ctx.empty k) q = some ⟨[],[a]⟩) :
    (closedInput g a q w).goal = [neg (form names a)] := by
  simp [goal,closedInput,translate,guards_empty]

end Input
end StockSponsor.Live.Gentzen

namespace GuardedSequentEditor.Source
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockSponsor.Live.Gentzen (Input)

/-- Direct literal raw admission. This additive API is not the historical
metered editor's larger Input.parse module. -/
def admit (k : Nat) (r : Root) : Option (Input k) :=
  if level : 1 < k then
    if len : r.context.length = k then
      match ok : infer r.context r.original with
      | none => none
      | some q => some ⟨level,r,len,q,ok⟩
    else none
  else none

theorem admitted {k : Nat} (i : Input k) :
    admit k i.root = some i := by
  rcases i with ⟨level,r,len,q,ok⟩
  unfold admit
  rw [dite_eq_left level,dite_eq_left len]
  split
  · rename_i e
    rw [ok] at e
    contradiction
  · rename_i q' e
    have u : q' = q := Option.some.inj (e.symm.trans ok)
    subst q'
    rfl

theorem origin {k : Nat} {r : Root} {i : Input k}
    (h : admit k r = some i) : i.root = r := by
  unfold admit at h
  split at h
  · split at h
    · split at h
      · contradiction
      · cases h
        rfl
    · contradiction
  · contradiction

theorem admissionExact {k : Nat} (r : Root) :
    (admit k r).isSome = true ↔
      1 < k ∧ r.context.length = k ∧ (infer r.context r.original).isSome = true := by
  by_cases level : 1 < k
  · by_cases len : r.context.length = k
    · unfold admit
      rw [dite_eq_left level,dite_eq_left len]
      split <;> simp [*]
    · simp [admit,level,len]
  · simp [admit,level]

#print axioms admitted
#print axioms origin
#print axioms admissionExact
end GuardedSequentEditor.Source
