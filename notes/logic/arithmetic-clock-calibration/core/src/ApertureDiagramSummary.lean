import ApertureDiagramLookupSound

/-! Information in a cache. A cache is decoded even on malformed input: every nonzero head counts as the positive colour. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def colour (v : Q B) := if head v=0 then false else true
def atCache (c : Bool) (v i u : Q B) :=
  v≠0 ∧ colour v=c ∧ first (tail v)=i ∧ second (tail v)=u
def read (c : Bool) (f i u : Q B) := atCache c (second f) i u
def stamp (c : Bool) (i u : Q B) := push (bit B c) (encode i u)

theorem colour_lit (v : Q B) :
    ifZero (head v) (numeral B 0) (numeral B 1) = bit B (colour v) := by
  unfold ifZero colour
  split <;> rfl

theorem stamp_colour (c : Bool) (i u : Q B) : colour (stamp c i u)=c := by
  cases c <;> simp [stamp,colour]

theorem from_stamp {b c : Bool} {i j u v : Q B}
    (h : atCache c (stamp b i u) j v) : c=b ∧ j=i ∧ v=u := by
  have e := h.2.1
  rw [stamp_colour] at e
  have q := h.2.2
  rw [stamp,tail_push,first_pair,second_pair] at q
  exact ⟨e.symm,q.1.symm,q.2.symm⟩

theorem cache_nonzero {c : Bool} {j u v : Q B} (h : atCache c v j u) : v≠0 := h.1

theorem recover {r m i u v : Q B} {c : Bool}
    (h : atCache c (shiftSummary m r v) i u) :
    atCache c v (first (tail v)) u ∧
    getCode r (bit B c) m (first (tail v))=S i ∧
    (c=true → getCode r 0 m 0=S 0) := by
  let f := colour v
  let j := getCode r (bit B f) m (first (tail v))
  have recov (a : v≠0) (b : j≠0)
      (d : atCache c (stamp f (one Code.pred j) (second (tail v))) i u)
      (e : f=true → getCode r 0 m 0=S 0) :
      atCache c v (first (tail v)) u ∧
      getCode r (bit B c) m (first (tail v))=S i ∧
      (c=true → getCode r 0 m 0=S 0) := by
    obtain ⟨rfl',ei,eu⟩ := from_stamp d
    refine ⟨⟨a,rfl'.symm,rfl,eu.symm⟩,?_,fun x => e (rfl'.symm.trans x)⟩
    rw [rfl',ei]
    change j=S (one Code.pred j)
    rcases split j with p|⟨s,p⟩
    · exact (b p).elim
    · rw [p,pred_next]
  simp only [shiftSummary,colour_lit] at h
  change atCache c (ifZero v 0 (ifZero j 0
    (ifZero (bit B f) (stamp f (one Code.pred j) (second (tail v)))
      (ifEq (getCode r 0 m 0) (S 0) (stamp f (one Code.pred j) (second (tail v))) 0)))) i u at h
  unfold ifZero ifEq at h
  split at h
  · exact (h.1 rfl).elim
  next a =>
    split at h
    · exact (h.1 rfl).elim
    next b =>
      split at h
      · rename_i z
        refine recov a b h ?_
        intro e; rw [e,bit_true] at z; exact (S_ne_zero _ z).elim
      · split at h
        · rename_i q; exact recov a b h (fun _ => q)
        · exact (h.1 rfl).elim

end
end Aperture.Names.Mixed.Numerics.Machine
