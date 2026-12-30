import StockSponsorPRADelayedBinaryQF
/-!
**Search terms** · bounded universal quantifier | QF closure | nonstandard initial segments | scan
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (two pair inc chooseZero)
variable {M : Type} [Ops M] [Model M]

private def scan (q : PR 2) : PR 3 := .recN .zero
  (chooseZero (two q (pair (.proj 2) (.proj 1)) (.proj 3)) (.proj 0) (inc .zero))

private theorem start (q : PR 2) (x e : M) : at3 (scan q) Z x e = Z := by
  unfold at3 scan
  rw [Equations.recZ,Equations.zero]

private theorem step (q : PR 2) (n x e : M) :
    at3 (scan q) (S n) x e = Z ↔
      at3 (scan q) n x e = Z ∧ at2 q (pairN x n) e = Z := by
  have run : at3 (scan q) (S n) x e =
      cond (at2 q (pairN x n) e) (at3 (scan q) n x e) O := by
    unfold at3 scan
    rw [Equations.recS,chooseE,twoE,pairE,Equations.proj,Equations.proj,
      Equations.proj,Equations.proj,incE,Equations.zero]
    rfl
  rw [run]
  by_cases h : at2 q (pairN x n) e = Z
  · rw [h,condZ]; simp
  rw [condNZ h]
  simp only [oneNeZero,h,and_false]

theorem initialSegment (p : M → Prop) (q : M → Prop) (hq : QF q)
    (base : q Z) (next : ∀ i, q (S i) ↔ q i ∧ p i) (n : M) :
    q n ↔ ∀ i, i <ₚ n → p i := by
  constructor
  · intro hn i hi
    apply Classical.byContradiction
    intro bad
    suffices ∀ j, q j → i <ₚ j → False from this n hn hi
    apply Model.induction
    · exact QF.imp hq (.imp (by unfold LTh LEq; pra_matrix) .bot)
    · intro _ lt
      exact notLT i (leTrans lt (leZ i))
    intro j ih hj lt
    obtain ⟨b,c⟩ := (next _).mp hj
    rcases leOrLt j i with l|r
    · apply bad
      have eq := invSub i j (lePred lt)
      rw [show j ⊖ₚ i = Z from l,addZ] at eq
      rwa [eq]
    exact ih b r
  intro h
  suffices ∀ j, j ≤ₚ n → q j from this n (leR _)
  apply Model.induction
  · exact QF.imp (by unfold LEq; pra_matrix) hq
  · exact fun _ => base
  intro i ih le
  exact (next _).mpr ⟨ih (leTrans (leStep _) le),h i le⟩

theorem boundedQF {p : M → M → Prop} {b : M → M}
    (hb : Term b) (hp : QF (fun z => p (F z) (G z))) :
    QF (fun x => ∀ i, i <ₚ b x → p x i) := by
  obtain ⟨q,e,h⟩ := packQF hp
  have eq : (fun x => ∀ i, i <ₚ b x → p x i) = (fun x => at3 (scan q) (b x) x e = Z) := by
    funext x
    apply propext
    symm
    apply initialSegment (p x) (fun n => at3 (scan q) n x e = Z) (by pra_matrix) (start ..)
    intro i
    rw [step,h,fstPair,sndPair]
  rw [eq]
  obtain ⟨r,d,hr⟩ := packTerm hb
  rw [show b = fun x => at2 r x d from funext fun x => (hr x).symm]
  pra_matrix

#print axioms boundedQF
end StockSponsor.PRA.Delayed
