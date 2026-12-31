import GradedClockReflection.Henkin
import FiniteOrderAnalysis.Internal.ApertureDiagramExact

namespace GradedClockReflection.StockUpper
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.Graded Aperture.PRA
open GradedClockReflection.Henkin GradedClockReflection.Matrix
noncomputable section

theorem legalBit {X : Type} [Ops X] [Model X] (g : Nat) (x : X) :
    at1 (Wide.legalCode g) x = Z ∨ at1 (Wide.legalCode g) x = O := by
  unfold at1 Wide.legalCode Wide.accept Aperture.Code.liveTest
  simp only [pra_eval]
  by_cases hx : x = Z
  · rw [hx,condZ]
    exact Or.inr rfl
  · rw [condNZ hx]
    unfold at1
    simp only [pra_eval]
    generalize (G (run (Aperture.Code.advance (Wide.kernel g)) (Aperture.PRA.tail x) (pairN (Aperture.PRA.tail x) (Aperture.PRA.S (pairN (Aperture.PRA.head x) (Aperture.PRA.lit Code.initial)))))) = z
    by_cases hz : z = Z
    · rw [hz,condZ]; exact Or.inl rfl
    · rw [condNZ hz]; exact Or.inr rfl

theorem matrixOne {X : Type} [Ops X] [Model X] (g : Nat) (b n : X)
    (h : at1 (Wide.legalCode g) (at2 addressPR n b) ≠ O) :
    at2 (gradeMatrix g) n b = O := by
  have hz := (legalBit g (at2 addressPR n b)).resolve_right h
  unfold at2 gradeMatrix rejectMatrix
  by_cases hg : Aperture.PRA.eval (Aperture.Code.one Aperture.Code.first (Aperture.Code.one Aperture.Code.second (PR.proj 1))) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0)) =
       Aperture.PRA.eval (Aperture.Code.constant g) (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0))
  · rw [eqIfSame _ _ _ _ _ hg,eqIfSame]
    · simp only [pra_eval]; rfl
    · change at2 (fixedTest g) n b = _
      unfold fixedTest at2
      rw [oneE]
      simp only [pra_eval]
      unfold addressPR at2 at hz
      rw [incE] at hz
      exact hz
  · rw [eqIfDiff _ _ _ _ _ hg]
    simp only [pra_eval]; rfl

def sentence (p : PR 2) : Fm :=
  .all .nat (.ex .nat (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))

theorem sentenceWf {k : Nat} (hk : 2 ≤ k) (p : PR 2) :
    (sentence p).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have h : Plane (sentence p) := Plane.every (Plane.some (Plane.represented _ _ _))
  refine (h 0 0 (List.replicate j 0)).trans ?_
  apply allN
  change FormOK 2 0 _
  apply representOK
  · intro i
    cases i using Fin.cases with
    | zero => exact varOK (by decide)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact varOK (by decide)
      | succ i => exact Fin.elim0 i
  · rfl

theorem sentenceSays {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (p : PR 2) :
    M.truth (sentence p) ↔ ∀ b : NumTm, ∃ n : NumTm,
      Graph M p (terms n (terms b Fin.elim0)) (.succ .zero) := by
  unfold sentence
  have d : SortTy.nat.level < k := by simp [SortTy.level]; omega
  apply Says.everyN (F := fun b => ∃ n : NumTm, Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
  · intro b _
    change M.truth (.ex .nat (fill 1 (b.lift 0) (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))) ↔ _
    rw [fillRep,termsMap,termsMap]
    have e : Aperture.Names.slot 1 (b.lift 0) (.var 1) = b.lift 0 := by simp [Aperture.Names.slot,NumTm.subst]
    rw [Aperture.Names.first,e]
    have emp (w : NumTm) (i : Nat) : (fun j : Fin 0 => Aperture.Names.slot i w (Fin.elim0 j)) = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [emp]
    change M.truth (.ex .nat (represent p _ (.succ .zero))) ↔ _
    change M.truth (.ex .nat (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
    apply Says.someN (F := fun n => Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
    · intro n _
      change M.truth (fill 0 n (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
      rw [fillRep,termsMap,termsMap]
      unfold Graph
      rw [emp]
      have e : Aperture.Names.slot 0 n (b.lift 0) = b := Assign.num_strip _ _
      rw [e]
      rfl
    · exact Shape.ready ⟨d,graphShape hk _ _ _⟩
  · exact Shape.ready ⟨d,d,graphShape hk _ _ _⟩


/-- Literal source proof of the represented numerical termination sentence,
in any finite sort theory admitting the actual rooted width-choice order. -/
theorem fromStock {k : Nat} (hk : 2 ≤ k) (g : Nat)
    (h : ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (Wide.program g))]⟩) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[sentence (gradeMatrix g)]⟩ := by
  apply (iffHenkin (sentenceWf hk _)).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  have hp : Terminates B.table (Wide.program g) := (iffStock _ hk).mp h M
  apply (sentenceSays M hk _).mpr
  intro b
  obtain ⟨n,hn⟩ := internalControlled B g hp (Numerics.lit B b)
  refine ⟨raw n,?_⟩
  apply (correct (B := B)).mpr
  rw [liftArgs,liftArgs,lit_raw]
  have e : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [e]
  change at2 (gradeMatrix g) n (Numerics.lit B b) = Numerics.lit B (.succ .zero)
  rw [lit_next,lit_zero,←praZero B,←praSucc]
  exact matrixOne g _ _ hn

#print axioms fromStock
#print axioms legalBit
#print axioms matrixOne
#print axioms sentenceWf
#print axioms sentenceSays

end
end GradedClockReflection.StockUpper
