import GuardedSequentEditor.Source.Input
import GuardedSequent.Certificate.Printer

/-! The original parse interface over the existing canonical
accepted-input owner, separated from operational proof construction. Existence of an audited cut-free tree does not
supply the original executable normalizer or its physical cost. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen Signed
open StockTheoryLeafEnvelope (Root)

variable {k : Nat}
namespace Input

theorem same {i j : Input k} (h : i.root = j.root) : i = j := by
  obtain ⟨_,r,_,_,a⟩ := i
  obtain ⟨_,t,_,_,b⟩ := j
  change r = t at h
  subst t
  cases Option.some.inj (a.symm.trans b)
  rfl

variable {r : Root} {i : Input k}

def parse (k : Nat) (r : Root) : Option (Input k) :=
  if g : 2 ≤ k then
    if h : r.context.length = k then
      match e : infer r.context r.original with
      | none => none
      | some q => some ⟨g,r,h,q,e⟩
    else none
  else none

theorem parsed (i : Input k) : parse k i.root = some i := by
  rw [parse,dite_eq_left (show 2 ≤ k from i.level),dite_eq_left i.len]
  split
  · rename_i e; rw [i.ok] at e; contradiction
  · exact congrArg some (Input.same rfl)

theorem origin (h : parse k r = some i) : i.root = r := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

theorem refused (k : Nat) (r : Root) : parse k r = none ↔ ¬ ∃ i : Input k, i.root = r := by
  constructor
  · rintro h ⟨i,rfl⟩
    rw [parsed] at h; contradiction
  · intro h
    cases e : parse k r with
    | none => rfl
    | some j => exact (h ⟨j,origin e⟩).elim


/-- Semantic availability only: this theorem supplies neither a runnable
normalizer nor a per-step accounting proof. -/
theorem normalizable (i : Input k) : ∃ p : RichGentzen.Tree, p.audit k i.goal = true := by
  have h := RichGentzen.elimination i.high i.ok
  rw [i.len] at h
  obtain ⟨p,hp⟩ := RichGentzen.Tree.complete h.2
  exact ⟨p, Bool.and_eq_true_iff.mpr ⟨RichGentzen.well_iff.mpr h.1,hp⟩⟩

end Input
#print axioms Input.parsed
#print axioms Input.refused
#print axioms Input.normalizable
end StockSponsor.Live.Gentzen
