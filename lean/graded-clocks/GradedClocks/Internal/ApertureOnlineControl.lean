import GradedClocks.Internal.ApertureBridge

/-! An unbounded control. The first reply bounds the first failed edge
of a descending sequence in ℕ. It need not itself be the failed index. -/
namespace Aperture.Pure.Online.Control
open Bridge Code Descent Cache

def less : PR 2 := ltIf (.proj 0) (.proj 1) (inc .zero) .zero
theorem lessOK (x y) : test less x y = 1 ↔ x < y := by
  unfold test less
  rw [runLt,runInc]
  change (if x < y then 1 else 0) = 1 ↔ _
  split <;> simp_all

def order : Order :=
  ⟨Nat.lt,Nat.decLt,Nat.lt_irrefl,Nat.lt_trans,
   fun x y => by change x = y ∨ x < y ∨ y < x; omega,Nat.lt_wfRel.wf⟩

def query := Addressed.Query.read 0 Addressed.Query.answer

def first : Witness query where
  term := .app (.var 0) zero
  typed := .app (a := N) (.var rfl) (zeroTyped _)
  realizes st op r hr := by
    intro k t post
    apply Runs.app
    apply Runs.var
    apply Runs.arg
    apply zeroOK
    intro v hv
    apply Runs.fn
    apply hr 0 v hv
    intro f hf
    apply post f
    intro p σ hp l u cont
    apply hf p σ hp
    intro g hg
    apply cont g
    intro a obs ha
    exact hg a obs ha

theorem fails (g : Stream) : ¬ Valid (test less) g (g 0+2) := by
  intro h
  have d : ∀ i, i ≤ g 0+1 → g i + i ≤ g 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have := (lessOK _ _).mp (h i (by omega))
      specialize ih (by omega)
      omega
  have := d (g 0+1) (by omega)
  omega

theorem exactReader : reader (test less) query [] = descent order := by
  apply firstTree
  intro g
  have exactFirst : Exact (test less) g 0 (reader (test less) query []) := by
    rw [query,reader]
    change Exact _ _ _ (fill _ (0+1) [] _)
    rw [fill]
    apply next
    simp only [List.length_nil,true_or,ite_true,fill,List.nil_append,lookup,
      List.getElem?_cons_zero,Option.getD_some,reader,List.length_cons]
    have valid : Valid (test less) g 1 := fun _ e => by omega
    have eq : cache g 1 = [g 0] := rfl
    rw [← eq]
    apply fillExact _ _ _ _ _ valid
    intro h
    exact False.elim (fails g (by rw [show g 0+2 = 1+(g 0+2-(0+1)) by omega]; exact h))
  obtain ⟨m,h,bad,reads⟩ := exactFirst
  refine ⟨m,⟨fun j hj => (lessOK _ _).mp (h j hj),fun h => bad ((lessOK _ _).mpr h)⟩,?_⟩
  have e : suffixFrom g 0 = g := by funext i; simp [suffixFrom]
  simpa [e] using reads

def term := seed (library less) first
def typing : Deriv [] (Pure.seed term) .ground := typedSeed (typed (library less) first)

theorem exactSeed (t : Obs) : Sees (Pure.seed term) t ↔ t = descent order := by
  rw [term,exactFork,exactReader]

-- Only the graph back end is conditional in this example.
theorem clock (b : Backend) :
    let ok := Width.fits (Factor.allSeals typing)
    Clean (Raw.rules (Raw.annotate (Factor.program typing) ok)) Aperture.start ∧
    Raw.runTree (Factor.program typing) ok false = descent order ∧
    Tree.Below (descent order) (cap (32 * (Syntax.H typing.rows + 1)) false) :=
  b.transfer typing ((exactSeed _).mpr rfl)

end Aperture.Pure.Online.Control
