import FiniteOrderAnalysis.Internal.ApertureHeightLookupSound

/-! Information in a cache. Arbitrary raw colours are preserved; only a designated finite grade yields a reading. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def atCache (c : Height.Hue vmax) (v i u : Q B) :=
  v≠0 ∧ head v = numeral B c.val ∧ first (tail v)=i ∧ second (tail v)=u
def read (c : Height.Hue vmax) (f i u : Q B) := atCache c (second f) i u
def stamp (c : Height.Hue vmax) (i u : Q B) := push (numeral B c.val) (encode i u)

theorem from_raw {c : Height.Hue vmax} {b i j u v : Q B}
    (h : atCache c (push b (encode i u)) j v) :
    b = numeral B c.val ∧ j=i ∧ v=u := by
  have e := h.2
  rw [head_push,tail_push,first_pair,second_pair] at e
  exact ⟨e.1,e.2.1.symm,e.2.2.symm⟩

theorem from_stamp {b c : Height.Hue vmax} {i j u v : Q B}
    (h : atCache c (stamp b i u) j v) : c=b ∧ j=i ∧ v=u := by
  obtain ⟨e,j,v⟩ := from_raw h
  exact ⟨Fin.ext (num_eq.mp e).symm,j,v⟩

theorem cache_nonzero {c : Height.Hue vmax} {j u v : Q B} (h : atCache c v j u) :
    v≠0 := h.1

theorem recover {r m i u v : Q B} {c : Height.Hue vmax}
    (h : atCache c (shiftSummary m r v) i u) :
    atCache c v (first (tail v)) u ∧
    getCode r (numeral B c.val) m (first (tail v))=S i ∧
    (∀ j : Fin (vmax+1), c=j.succ → getCode r (numeral B j.val) m 0=S 0) := by
  let f := head v
  let j := getCode r f m (first (tail v))
  have recov (a : v≠0) (b : j≠0)
      (d : atCache c (push f (encode (one Code.pred j) (second (tail v)))) i u)
      (e : f≠0 → getCode r (one Code.pred f) m 0=S 0) :
      atCache c v (first (tail v)) u ∧
      getCode r (numeral B c.val) m (first (tail v))=S i ∧
      (∀ n : Fin (vmax+1), c=n.succ → getCode r (numeral B n.val) m 0=S 0) := by
    obtain ⟨ef,ei,eu⟩ := from_raw d
    refine ⟨⟨a,ef,rfl,eu.symm⟩,?_,?_⟩
    · rw [←ef,ei]
      change j=S (one Code.pred j)
      rcases split j with p|⟨s,p⟩
      · exact (b p).elim
      · rw [p,pred_next]
    · intro n en
      rw [ef,en] at e
      have q := e (S_ne_zero _)
      change getCode r (one Code.pred (S (numeral B n.val))) m 0 = S 0 at q
      rw [pred_next] at q
      exact q
  let k := push f (encode (one Code.pred j) (second (tail v)))
  change atCache c (ifZero v 0 (ifZero j 0
    (ifZero f k (ifEq (getCode r (one Code.pred f) m 0) (S 0) k 0)))) i u at h
  unfold ifZero ifEq at h
  split at h
  · exact (h.1 rfl).elim
  next a =>
    split at h
    · exact (h.1 rfl).elim
    next b =>
      split at h
      · rename_i z
        exact recov a b h (fun e => (e z).elim)
      · split at h
        · rename_i q; exact recov a b h (fun _ => q)
        · exact (h.1 rfl).elim

end
end Aperture.Names.Mixed.Numerics.Colours.Machine
