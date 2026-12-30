import StockSponsorPRADelayedMatrixMake
import StockSponsorPRADelayedBounded
/-!
**Search terms** · EqSubst | QF invariant | stored scope entries | stable operand lookup
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

def Stored (b : M) := ∀ i, i <ₚ size b → Stable (G (valAtM i b))

theorem stored_qf : QF (Stored (M:=M)) := by
  apply boundedQF (p:=fun b i => Stable (G (valAtM i b))) (b:=size)
  · unfold size; pra_matrix
  unfold Stable Numeric.Safe wfEM closedEM liftSlot valAtM run pairN tri F G
  pra_matrix

theorem stored_cons (s x b : M) : Stored (held s x b) ↔ Stable x ∧ Stored b := by
  unfold Stored held
  rw [size_cons]
  constructor
  · intro h
    have z := h Z (leSucc (leZ _))
    rw [valAtM_cons_Z,sndPair] at z
    refine ⟨z,fun i hi => ?_⟩
    have e := h (S i) (leSucc hi)
    rwa [valAtM_cons_S] at e
  rintro ⟨z,t⟩ i hi
  by_cases e : i = Z
  · rwa [e,valAtM_cons_Z,sndPair]
  rw [← pos e] at hi ⊢
  rw [valAtM_cons_S]
  exact t _ (lePred hi)

theorem stored_nominal : ∀ b : M, at1 nominalScope b = O → Stored b := by
  apply strongQF
  · exact QF.imp (by pra_matrix) stored_qf
  intro b ih h
  by_cases z : b = Z
  · intro i hi
    rw [z,size_zero] at hi
    exact False.elim (notLT i (leTrans hi (leZ i)))
  obtain ⟨t,a,r,rfl⟩ : ∃ t a r, b = consN (pairN t a) r :=
    ⟨_,_,_,by rw [StockPairRaw.pair_eta,cons_eta _ z]⟩
  obtain ⟨ha,hr⟩ := (cons_iff _ _ _).mp h
  apply (stored_cons ..).mpr
  refine ⟨?_,ih _ (consGrows ..) hr⟩
  rw [ha]
  exact ⟨safe_p ..,lift_p ..⟩

theorem stored_read (b s i : M) (h : Stored b) :
    Stable (readName b s i) := by
  let good := fun w : M => Stored (F w) → Stable (readName (F w) s (G w))
  have all : ∀ w, good w := by
    apply strongQF
    · unfold good
      refine QF.imp (qfAt stored_qf fst_term) ?_
      unfold Stable Numeric.Safe wfEM closedEM liftSlot readName entries rows foldrM F G ePM node2M consN pairN tri
      pra_matrix
    intro w ih
    obtain ⟨b,i,rfl⟩ : ∃ b i, w = pairN b i := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold good at *
    rw [fstPair,sndPair]
    intro legal
    by_cases e : b = Z
    · rw [e,read_empty]
      exact ⟨safe_p ..,lift_p ..⟩
    obtain ⟨t,a,r,rfl⟩ : ∃ t a r, b = consN (pairN t a) r :=
      ⟨_,_,_,by rw [StockPairRaw.pair_eta,cons_eta _ e]⟩
    obtain ⟨ha,hr⟩ := (stored_cons _ _ _).mp legal
    have rec' (j : M) (le : j ≤ₚ i) : Stable (readName r s j) := by
      have q := ih (pairN r j) (pair_drop (consGrows _ _) le)
      rw [fstPair,sndPair] at q
      exact q hr
    by_cases eq : t = s
    · subst t
      by_cases z : i = Z
      · rw [z,Numeric.read_head]; exact ha
      rw [← pos z,Numeric.read_tail]
      apply rec'
      exact leTrans (leStep _) (by rw [pos z]; exact subSelf _)
    · rw [read_skip _ _ _ _ _ eq]
      exact rec' i (subSelf _)
  have a := all (pairN b i)
  unfold good at a
  rw [fstPair,sndPair] at a
  exact a h


#print axioms stored_qf
#print axioms stored_nominal
#print axioms stored_read
end StockSponsor.PRA.Delayed.Covariance
