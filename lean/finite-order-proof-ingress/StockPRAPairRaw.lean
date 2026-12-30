import OriginalSeedRecoder.Arithmetic.PRAPair

/-! All-model packed-number eliminator. Pair projections on constructed
words alone do not justify reading arbitrary numerical input. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockPairRaw
open Bridge
variable {M : Type} [Ops M] [Model M]

theorem pair_eta (w : M) : pairN (F w) (G w) = w := by
  refine Model.induction (fun i => pairN (F i) (G i) = i) ?_ ?_ ?_ w
  · unfold pairN tri F G
    pra_matrix
  · simp only [fstZ,sndZ,pairN,addZ,triZ]
  · intro w e
    by_cases hit : tri (S (G w)) = S w
    · rw [fstS,sndSHit _ hit,condZ,pairN,addZ,addZ]
      exact hit
    · have fx : F w ≠ Z := by
        intro z
        apply hit
        have k := e
        rw [pairN,z,addZero] at k
        rw [triS,k]
      have sum : P (F w) ⊕ₚ S (G w) = F w ⊕ₚ G w := by
        rw [addS,← addSucc,pos fx]
      rw [fstS,sndSMiss _ hit,condS,pairN,sum,addS,← pairN,e]

theorem tri_large (w : M) : w ≤ₚ tri w := by
  refine Model.induction (fun i => i ≤ₚ tri i) ?_ ?_ ?_ w
  · unfold LEq tri
    pra_matrix
  · exact leZ _
  · intro i h
    rw [triS]
    exact leSucc (leTrans h (leParts _ _))

theorem pair_large (a b : M) : a ⊕ₚ b ≤ₚ pairN a b :=
  leTrans (tri_large _) (leParts _ _)

theorem cons_eta (w : M) (h : w ≠ Z) : consN (head w) (tail w) = w := by
  rw [consN,head,tail,pair_eta,pos h]

theorem head_tail_fit (w : M) (h : w ≠ Z) : S (head w ⊕ₚ tail w) ≤ₚ w := by
  have e := leSucc (pair_large (head w) (tail w))
  change _ ≤ₚ consN (head w) (tail w) at e
  rw [cons_eta w h] at e
  exact e

theorem head_zero : head (Z : M) = Z := by rw [head,predZ,fstZ]
theorem tail_zero : tail (Z : M) = Z := by rw [tail,predZ,sndZ]

def mass : Nat → M → M
  | 0,_ => Z
  | n+1,w => head w ⊕ₚ mass n (tail w)

theorem mass_zero (n : Nat) : mass n (Z : M) = Z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,head_zero,tail_zero,ih,addZ]

theorem mass_fit (n : Nat) (w : M) : mass n w ≤ₚ w := by
  induction n generalizing w with
  | zero => exact leZ _
  | succ n ih =>
    by_cases h : w = Z
    · rw [h,mass_zero]; exact leZ _
    · exact leTrans (leAddLeft _ (ih (tail w)))
        (leTrans (leStep _) (head_tail_fit w h))

theorem mass_strict (n : Nat) (w : M) (h : w ≠ Z) : S (mass n w) ≤ₚ w := by
  cases n with
  | zero => rw [← pos h]; exact leSucc (leZ _)
  | succ n =>
    exact leTrans (leSucc (leAddLeft _ (mass_fit n (tail w)))) (head_tail_fit w h)

#print axioms pair_eta
#print axioms mass_strict
end Aperture.PRA.StockPairRaw
