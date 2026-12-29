import SourceProofTransport.Source.StockHigherCovNatTermBase
import SourceProofTransport.Source.StockScopedDescMove

/-! Nat descriptor grammar for lower calls from higher-set covariance.
New only the authored .natTermSelf case; no assumed Number guard of the
compound expression. Read, reversed read and compositions use real rows. -/
namespace StockHigherCovNatScope
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockScopedDescMove StockNatExposurePass
open StockLowerNatSupport StockPreparedNatPair StockHigherCovNatTermBase

inductive Here (k : Nat) (C : Br) (off : Nat) : Desc → E → E → Prop where
  | read {x y i} : OK k [] x (.obj 0) → OK k [] y (.obj 0) →
      C[off+i]? = some (pos (.equality .nat x y)) → Here k C off (.read x y i) x y
  | term (p : NatTerm) : Base k ⟨p.authored,p.values,(p.raise off).basis⟩ C →
      OK k [] p.value (.obj 0) → Here k C off (.natTermSelf p) p.value p.value
  | sym {u x y} : Here k C off u x y → Here k C off (.sym u) y x
  | trans {d e x y z} : Here k C off d x y → Here k C off e y z →
      Here k C off (.trans d e) x z

theorem raiseJoin (p : NatTerm) (i j : Nat) :
    (p.raise i).raise j = p.raise (i+j) := by
  cases p
  simp only [NatTerm.raise,List.map_map,Function.comp_def]
  congr 1
  simp only [Nat.add_assoc,Nat.add_left_comm]

theorem termBaseLater {k : Nat} {C D : Br} {i j : Nat} (P : Between C D i j)
    (p : NatTerm) (a : Base k ⟨p.authored,p.values,(p.raise i).basis⟩ C) :
    Base k ⟨p.authored,p.values,(p.raise j).basis⟩ D := by
  obtain ⟨S,rfl,rfl⟩ := P.witness
  have A : Supported k C p.value (.term (p.raise i)) := .term (p.raise i) rfl a
  have B := added S A
  change Supported k (S++C) p.value (.term ((p.raise i).raise S.length)) at B
  rw [raiseJoin] at B
  cases B with | term _ _ h => exact h

theorem exposeExact {k : Nat} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Here k C off d x y) :
    ∀ {D : Br} {i : Nat}, Between C D off i → Nonempty (Pass k D d i x y) := by
  induction h with
  | read tx ty at' =>
    intro D i h
    exact ⟨.read (h.keep at') tx ty⟩
  | term q H T =>
    intro D i h
    exact ⟨termPass q (termBaseLater h q H) T⟩
  | sym _ ih =>
    intro D i h
    obtain ⟨p⟩ := ih h
    exact ⟨p.sym⟩
  | trans _ _ il ir =>
    intro D i h
    obtain ⟨p⟩ := il h
    have e : Between C (p.before++D) off (i+p.before.length) := by
      have q := h.extend (F := p.before++D) ⟨p.before,rfl⟩
      simpa only [List.length_append,Nat.add_sub_cancel] using q
    obtain ⟨q⟩ := ir e
    exact ⟨p.trans q⟩

end StockHigherCovNatScope
