import FiniteOrderAnalysis.Internal.ApertureDiagramTotal
import FiniteOrderAnalysis.Internal.ApertureDiagramTag
import FiniteOrderAnalysis.Internal.ApertureDiagramExact

/-!
Literal same-sort pullback of a numerical comparison under x ↦ x+2.
The public historical marker comparator reserves two seed numbers below
the actual history codes. Removing those two numbers specializes this
lemma to the padded history order on all naturals, with no seed points
counted as histories. The proof maps a hypothetical graph inside the
same Henkin model, not an external sequence of standard numbers.
-/
namespace NativeQuery.MarkerShift
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed
open Aperture.Bridge Aperture.Formula
noncomputable section

def shiftOrder (p : PR 2) : PR 2 :=
  Aperture.Code.two p
    (Aperture.Code.inc (Aperture.Code.inc (.proj 0)))
    (Aperture.Code.inc (Aperture.Code.inc (.proj 1)))

theorem shiftExact (p : PR 2) (y x : Nat) :
    test (shiftOrder p) y x = test p (y+2) (x+2) := by
  change (Aperture.Code.two p
    (Aperture.Code.inc (Aperture.Code.inc (.proj 0)))
    (Aperture.Code.inc (Aperture.Code.inc (.proj 1)))).eval
      (cons y (cons x Fin.elim0)) = _
  rw [Aperture.Code.runTwo, Aperture.Code.runInc, Aperture.Code.runInc,
    Aperture.Code.runInc, Aperture.Code.runInc]
  rfl

theorem incGraph {k n : Nat} {M : Henkin k} (hk : 2 ≤ k)
    {f : PR n} {xs : Terms n} {y : NumTm} (h : Graph M f xs y) :
    Graph M (Aperture.Code.inc f) xs y.succ := by
  rw [Aperture.Code.inc,Aperture.Code.one,compGraph hk]
  refine ⟨terms y Fin.elim0,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact Fin.elim0 j
  · exact Equal.refl hk _

theorem twiceProjGraph {k : Nat} {M : Henkin k} (hk : 2 ≤ k)
    (xs : Terms 2) (j : Fin 2) :
    Graph M (Aperture.Code.inc (Aperture.Code.inc (.proj j))) xs (xs j).succ.succ :=
  incGraph hk (incGraph hk (show Graph M (.proj j) xs (xs j) from Equal.refl hk _))

/-- The literal represented comparison after precomposition, at
arbitrary numerical parameter terms in the same model. -/
theorem shiftedGraph {k : Nat} {M : Henkin k} (hk : 2 ≤ k)
    (p : PR 2) (xs : Terms 2) (z : NumTm)
    (h : Graph M (shiftOrder p) xs z) :
    Graph M p (fun j => (xs j).succ.succ) z := by
  rw [shiftOrder, Aperture.Code.two, compGraph hk] at h
  obtain ⟨ys,hy,ht⟩ := h
  apply Graph.input ht hk
  intro j
  cases j using Fin.cases with
  | zero => exact unique hk (hy 0) (twiceProjGraph hk xs 0)
  | succ j =>
    cases j using Fin.cases with
    | zero => exact unique hk (hy 1) (twiceProjGraph hk xs 1)
    | succ j => exact Fin.elim0 j

def imagePred {k : Nat} (M : Henkin k) (G : Nat) (z : NumTm) :=
  ∃ i x : NumTm, M.truth (record G i x) ∧ Equal M (tag i x.succ.succ) z

theorem imagePredFormula {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (G : Nat) :
    Test M .nat (imagePred M G) := by
  unfold Test imagePred
  refine Form.some (s := .nat) (F := fun i (z : NumTm × Unit) =>
    ∃ x : NumTm, M.truth (record G i x) ∧ Equal M (tag i x.succ.succ) z.1) (by simp [SortTy.level]; omega) ?_
  refine Form.some (s := .nat) (F := fun x (z : NumTm × (NumTm × Unit)) =>
    M.truth (record G z.1 x) ∧ Equal M (tag z.1 x.succ.succ) z.2.1) (by simp [SortTy.level]; omega) ?_
  apply Form.conj
  · exact Form.mem (s := .nat) M (by simp [SortTy.level]; omega)
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old) (Atom.fresh .nat _))
      ((Atom.fixed (.set .nat) G).old.old.old)
  · exact Form.eq M (s := .nat) (by simp [SortTy.level]; omega)
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old)
        ((Atom.fresh .nat _).next.next))
      ((Atom.fresh .nat base).old.old)

theorem shiftedRecord {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (G : Nat) :
    ∃ H : Nat, ∀ i y : NumTm, M.truth (record H i y) ↔
      ∃ x : NumTm, M.truth (record G i x) ∧ Equal M x.succ.succ y := by
  obtain ⟨H,hH⟩ := (imagePredFormula M hk G).comprehension (by simp [SortTy.level]; omega)
  refine ⟨H,fun i y => ?_⟩
  change Member M .nat (tag i y) H ↔ _
  rw [hH]
  constructor
  · rintro ⟨j,x,hx,he⟩
    obtain ⟨hji,hxy⟩ := tagInjective M hk _ _ _ _ he
    refine ⟨x,?_,hxy⟩
    exact Member.change (s := .nat) (by simp [SortTy.level]; omega)
      (Equal.tagged hk hji (Equal.refl hk x)) hx
  · rintro ⟨x,hx,he⟩
    exact ⟨i,x,hx,Equal.tagged hk (Equal.refl hk i) he⟩

/-- Removing the two initial marker seeds is a same-sort arithmetic
proof, not merely an external order embedding. -/
theorem shiftTerminates {k : Nat} (hk : 2 ≤ k) (M : Henkin k)
    (p : PR 2) (hp : Terminates M p) : Terminates M (shiftOrder p) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,hG⟩ := chain.mp h
  obtain ⟨H,hH⟩ := shiftedRecord M hk G
  apply (chain.mpr ⟨H,?_⟩) hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := hG.1.1 i
    exact ⟨x.succ.succ,(hH i _).mpr ⟨x,hx,Equal.refl hk _⟩⟩
  · intro i x y hh
    obtain ⟨a,ha,ea⟩ := (hH i x).mp hh.1
    obtain ⟨b,hb,eb⟩ := (hH i y).mp hh.2
    exact Equal.trans hk (Equal.symm hk ea)
      (Equal.trans hk (Equal.atNext hk (Equal.atNext hk (hG.1.2 i a b ⟨ha,hb⟩))) eb)
  · intro i x y hx hy
    obtain ⟨a,ha,ea⟩ := (hH i x).mp hx
    obtain ⟨b,hb,eb⟩ := (hH i.succ y).mp hy
    have e := shiftedGraph hk p (terms b (terms a Fin.elim0)) (.succ .zero)
      (hG.2 i a b ha hb)
    apply Graph.input e hk
    intro j
    cases j using Fin.cases with
    | zero => exact eb
    | succ j =>
      cases j using Fin.cases with
      | zero => exact ea
      | succ j => exact Fin.elim0 j

theorem shiftStock {k : Nat} (hk : 2 ≤ k) (p : PR 2)
    (hp : ∃ a : Pf, infer (Ctx.empty k) a =
      some ⟨[],[WO (formula p)]⟩) :
    ∃ a : Pf, infer (Ctx.empty k) a =
      some ⟨[],[WO (formula (shiftOrder p))]⟩ :=
  (iffStock _ hk).mpr fun M => shiftTerminates hk M p ((iffStock _ hk).mp hp M)

end
#print axioms shiftExact
#print axioms shiftStock
end NativeQuery.MarkerShift
