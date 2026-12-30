import FiniteOrderCollapsing.FlatBH
import CollapsingOrdinals.Syntax
/-! Thin concrete alias for the generic, genuinely stage-free surface syntax. -/
namespace FlatBH.Surface
open StagedOperatorBound (Label)

abbrev Term := SingleBH.Surface.Term Label
namespace Term
abbrev encode (a : Term) := SingleBH.Surface.Term.encode a
abbrev decode (a : FlatBH.Term) := SingleBH.Surface.Term.decode a
abbrev decodeEncode := @SingleBH.Surface.Term.decodeEncode Label
abbrev encodeDecode := @SingleBH.Surface.Term.encodeDecode Label FlatBH.config
end Term

scoped syntax "ψ⟨" term ";" term,* "⟩" : term
macro_rules
  | `(ψ⟨$a:term; $xs:term,*⟩) => `(SingleBH.Surface.Term.psi $a [$xs,*])
scoped notation "nat⟦" i "⟧" => SingleBH.Surface.Term.natural i

abbrev valid := SingleBH.Surface.valid FlatBH.config
abbrev compare := SingleBH.Surface.compare FlatBH.config
abbrev level := SingleBH.Surface.level FlatBH.config
abbrev validDecode := @SingleBH.Surface.validDecode Label FlatBH.config
abbrev compareDecode := @SingleBH.Surface.compareDecode Label FlatBH.config

def encodeLegal (g : Nat) (a : {a : Term // valid g a = true}) : {a : FlatBH.Term // FlatBH.valid g a = true} := ⟨Term.encode a.val,a.property⟩
def decodeLegal (g : Nat) (a : {a : FlatBH.Term // FlatBH.valid g a = true}) : {a : Term // valid g a = true} := ⟨Term.decode a.val,validDecode a.property⟩
theorem leftInv (g : Nat) (a : {a : Term // valid g a = true}) : decodeLegal g (encodeLegal g a) = a := Subtype.ext (Term.decodeEncode _)
theorem rightInv (g : Nat) (a : {a : FlatBH.Term // FlatBH.valid g a = true}) : encodeLegal g (decodeLegal g a) = a := Subtype.ext (Term.encodeDecode a.property)

open Aperture.Tier
open Aperture.Tier.Native (CBV)

def boundSource {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) : Term :=
  .psi (.endpoint (FiniteTrace.OperatorCertificate.extract d)) []

def assignSource {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) (p : List (Nat × Nat)) : Option Term :=
  (FlatBH.assignSource d p).map Term.decode

theorem boundLegal {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) : valid g (boundSource d) = true :=
  FlatBH.boundSourceLegal d

theorem sourceDescent {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) {p q : List (Nat × Nat)}
    (step : FiniteTrace.StructuralMajorant.compareChecked (FiniteTrace.StructuralMajorant.assign m) p q = some .lt) :
    ∃ x y, assignSource d p = some x ∧ assignSource d q = some y ∧ valid g x = true ∧ valid g y = true ∧
      compare x y = .lt ∧ compare y (boundSource d) = .lt := by
  obtain ⟨x,y,hx,hy,hx',hy',hxy,hyb⟩ := FlatBH.sourceDescent d step
  refine ⟨Term.decode x,Term.decode y,by simp [assignSource,hx],by simp [assignSource,hy],validDecode hx',validDecode hy',?_,?_⟩
  · exact (compareDecode hx' hy').trans hxy
  · change FlatBH.compare (SingleBH.Surface.Term.encode (SingleBH.Surface.Term.decode y)) (FlatBH.boundSource d) = .lt
    rw [Term.encodeDecode hy']
    exact hyb

#print axioms Term.decodeEncode
#print axioms Term.encodeDecode
#print axioms leftInv
#print axioms rightInv
#print axioms sourceDescent
end FlatBH.Surface
