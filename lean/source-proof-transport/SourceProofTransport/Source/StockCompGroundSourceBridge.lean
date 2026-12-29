import SourceProofTransport.Source.StockCompGroundPlug
import SourceProofTransport.Source.StockGroundSource

/-! Unrun Comp-specific specialization of the independent generic source
shift lemma. No duplicate formula induction. The new W sort differs from
the element sort, but old captures can have either sort or belong to an
earlier nominal Fresh scope. -/
namespace StockCompGroundSourceBridge
open Z3Source RichGentzen RichGentzen.Signed StockCompGroundPlug

private theorem elem_ne_witness (s : SortTy) : s ≠ .set s := by
  intro e
  have h := congrArg SortTy.level e
  change s.level = s.level+1 at h
  omega

/-- The element occupies target slot0, new W takes target slot1, and named
old support of every sort has invariant quotation. This equality is at
the level of complete typed-coordinate maps, not formula extensionality. -/
theorem enter_comp (ν : Names) (N : Nominal ν) (s : SortTy) :
    enter (enter ν (.set s)) s =
      StockGroundSource.insertName (enter ν s) (.set s) 0 (.slot 1) := by
  funext t i
  have hSW := elem_ne_witness s
  have hWS := Ne.symm hSW
  by_cases es : t = s
  · subst t
    cases i with
    | zero => simp [enter,StockGroundSource.insertName,hSW]
    | succ i =>
      obtain ⟨n,h⟩ := N s i
      simp [enter,StockGroundSource.insertName,hSW,h,E.up]
  · by_cases ew : t = .set s
    · subst t
      cases i with
      | zero => simp [enter,StockGroundSource.insertName,hWS,E.up]
      | succ i =>
        obtain ⟨n,h⟩ := N (.set s) i
        simp [enter,StockGroundSource.insertName,hWS,h,E.up]
    · obtain ⟨n,h⟩ := N t i
      simp [enter,StockGroundSource.insertName,es,ew,h,E.up]

theorem matrix_shift (ν : Names) (N : Nominal ν) (s : SortTy) (χ : Fm) :
    matLiftAt ν s χ = matAt ν s χ := by
  unfold matLiftAt matAt
  rw [enter_comp ν N s]
  exact StockGroundSource.formLift (enter ν s) (.set s) 0 (.slot 1) χ

/-- Every actual admitted Comp judgement in any reconstructed lexical
scope has the exact canonical Good/Spec ground plug equation. This theorem
does not assert a literal inhabitant of either proof field; material and
old custody remain separate. -/
theorem complete_shift {c : Ctx} {s : SortTy} {χ : Fm} {q : Seq}
    (bs : List StockTheoryLeafEnvelope.Binder)
    (hk : 1 < c.length) (src : infer c (.comp s χ) = some q) :
    let ν := StockTheoryLeafEnvelope.nominal bs
    let a := matAt ν s χ
    let g := E.guard s (.slot 0)
    let w := StockCanonicalSpec.witness s.level g a
    form ν (compFormula s χ) = E.ex (s.level+1) (shell s g a) ∧
    E.plug w 0 (shell s g a) =
      .conj (E.guard (.set s) w) (StockCanonicalSpec.canonicalSpec s.level g a) :=
  scoped_source_open bs hk src (matrix_shift _ (sealed_nominal bs) s χ)

end StockCompGroundSourceBridge

#print axioms StockCompGroundSourceBridge.matrix_shift
#print axioms StockCompGroundSourceBridge.complete_shift
