import SourceProofTransport.Source.StockPreparedNatPair

/-! Each already prepared signed Nat covariance leaf sets precisely
the two linked Number guards, independently of the proof output. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockNatPairHistorical
open Z3Source RichGentzen RichGentzen.Signed
open StockNatMatrixCov StockScopedLinkedNumber

def leftRoof (p : NatPair) : Br := neg (.number p.l.value)::p.roof

def rightRoof (p : NatPair) : Br :=
  neg (.number p.r.value)::neg (.conj (.number p.r.value) (.eq p.l.value p.r.value))::p.roof

def pack (p : NatPair) (l r : Tree) : Tree :=
  .andF (.number p.l.value) (.conj (.number p.r.value) (.eq p.l.value p.r.value))
    l (.andF (.number p.r.value) (.eq p.l.value p.r.value) r (.clashE p.line))

theorem exact {k : Nat} {p : NatPair} {out : Tree}
    (ok : p.solve k = some out) :
    ∃ l r,
      prepareNumber k p.l.decode (p.l.layoutAt 1) p.l.term (leftRoof p) = some l ∧
      prepareNumber k p.r.decode (p.r.layoutAt 2) p.r.term (rightRoof p) = some r ∧
      out = pack p l r ∧ out.audit k p.roof = true := by
  change (if p.line.ends ≠ (p.l.value,p.r.value) then none else
    (prepareNumber k p.l.decode (p.l.layoutAt 1) p.l.term (leftRoof p)).bind
      (fun l => (prepareNumber k p.r.decode (p.r.layoutAt 2) p.r.term (rightRoof p)).bind
        (fun r => if (pack p l r).audit k p.roof then some (pack p l r) else none))) = some out at ok
  by_cases eq : p.line.ends = (p.l.value,p.r.value)
  · rw [ite_eq_right (not_not_intro eq)] at ok
    cases el : prepareNumber k p.l.decode (p.l.layoutAt 1) p.l.term (leftRoof p) with
    | none => simp [el] at ok
    | some l =>
      simp only [el,Option.bind_some] at ok
      cases er : prepareNumber k p.r.decode (p.r.layoutAt 2) p.r.term (rightRoof p) with
      | none => simp [er] at ok
      | some r =>
        simp only [er,Option.bind_some] at ok
        split at ok
        · rename_i yes
          exact ⟨l,r,rfl,rfl,(Option.some.inj ok).symm,(Option.some.inj ok) ▸ yes⟩
        · contradiction
  · rw [ite_eq_left eq] at ok
    contradiction

#print axioms exact
end StockNatPairHistorical
