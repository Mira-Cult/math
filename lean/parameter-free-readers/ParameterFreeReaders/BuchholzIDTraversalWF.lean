import ParameterFreeReaders.BuchholzIDStandard
import ParameterFreeReaders.BuchholzCuts

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

theorem wrapIterB (i n k : Nat) : wrapIter i n (B i k)=B i (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrapIter,ih]; rfl

/-- The actual normalized proof tree is accessible, by inverse simulation
through the checked finite conventional cut. -/
def NumericalChild (B : Bank) (truth : Nat → List Nat → Bool) (q h : Proof) : Prop :=
  ∃ n,ActualChoice B truth h n q

theorem LegalNormalizedState.accessible {B : Bank} {truth : Nat → List Nat → Bool}
    (m k : Nat) (hm : 0<m) (s : LegalNormalizedState B truth)
    (hb : LT s.raw.term (D 0 (Buchholz.B m k))) :
    Acc (NumericalChild B truth) s.raw.proof := by
  let t : {t : Term // Legal t ∧ LT t (D 0 (Buchholz.B m k))} := ⟨s.raw.term,s.legal,hb⟩
  have aux : ∀ (t : {t : Term // Legal t ∧ LT t (D 0 (Buchholz.B m k))}),
      ∀ (s : LegalNormalizedState B truth), s.raw.term=t.val →
        Acc (NumericalChild B truth) s.raw.proof := by
    intro t
    apply (finiteCutWF m k hm).induction t
    intro t ih s hs
    constructor
    intro q hq
    obtain ⟨n,hn⟩ := hq
    obtain ⟨c,hc,he⟩ := s.stepMatches n q hn
    let next : {t : Term // Legal t ∧ LT t (D 0 (Buchholz.B m k))} :=
      ⟨c.next.raw.term,c.next.legal,trans c.strict (hs ▸ t.property.2)⟩
    have hlt : LT next.val t.val := by simpa only [←hs] using c.strict
    have h := ih next hlt c.next rfl
    rwa [he] at h
  exact aux t s rfl

theorem compileAccessible (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) :
    Acc (NumericalChild B truth) (.D 0 (EIter h.degree h)) := by
  let s := compileLegal B truth ν hν h hi hg
  have hb := compileRawRootBound B truth ν hν h hi hg
  change LT s.raw.term (D 0 (wrapIter ν h.degree (Buchholz.B ν 3))) at hb
  rw [wrapIterB] at hb
  exact s.accessible ν (3+h.degree) hν hb

#print axioms LegalNormalizedState.accessible
#print axioms compileAccessible

end ParameterFreeReaders.Buchholz.ID
