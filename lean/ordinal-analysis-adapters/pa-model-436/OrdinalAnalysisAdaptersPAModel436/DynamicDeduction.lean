import OrdinalAnalysisAdaptersPAModel436.PAPropositionalProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Finite derivation scheme over actual numerical formula-code expressions.
Leaves contain actual proof-code expressions, not an assertion that there is
a proof. A separate certificate predicate checks every leaf. -/
inductive CodeHyp {k:Nat} (p:PR k) : List (PR k)→Type
  | here (Γ) : CodeHyp p (p::Γ)
  | there {q Γ} : CodeHyp p Γ→CodeHyp p (q::Γ)

inductive CodeDeriv {k:Nat} (Γ:List (PR k)):PR k→Type
  | hyp {p} : CodeHyp p Γ→CodeDeriv Γ p
  | raw (p c:PR k) : CodeDeriv Γ p
  | mp {p q} : CodeDeriv Γ (mkImp p q)→CodeDeriv Γ p→CodeDeriv Γ q

def CodeDeriv.Good (v:Fin k→M) {Γ:List (PR k)}{p:PR k} : CodeDeriv Γ p→Prop
  | .hyp _ => VForm (eval p v)
  | .raw p c => VForm (eval p v) ∧ VProof (eval c v) (eval p v)
  | .mp d e => CodeDeriv.Good v d ∧ CodeDeriv.Good v e ∧ VForm (eval p v)

theorem CodeDeriv.formValid (v:Fin k→M){Γ:List (PR k)}{p:PR k}(d:CodeDeriv Γ p)(h:d.Good v):VForm (eval p v) := by
  cases d with
  | hyp=>exact h
  | raw=>exact h.1
  | mp=>exact h.2.2

/-- Syntactic deduction, compiling the real Hilbert k1/k2/identity
proof constructors. The operation is purely structural, not a proof search. -/
def CodeDeriv.deduce {Γ:List (PR k)}{g p:PR k} : CodeDeriv (g::Γ) p→CodeDeriv Γ (mkImp g p)
  | .hyp (.here _) => .raw _ (identityCode g)
  | .hyp (.there h) => .mp (.raw _ (k1Proof p g)) (.hyp h)
  | .raw p c => .mp (p:=p) (.raw (mkImp p (mkImp g p)) (k1Proof p g)) (.raw p c)
  | .mp (p:=p') d e => .mp (.mp (.raw _ (k2Proof g p' p)) d.deduce) e.deduce

theorem CodeDeriv.deduceGood {Γ:List (PR k)}{g p:PR k}(d:CodeDeriv (g::Γ) p)
    (v:Fin k→M)(hg:VForm (eval g v))(h:d.Good v) : d.deduce.Good v := by
  induction d with
  | hyp h' =>
    cases h' with
    | here=>simp only [deduce,Good];exact ⟨validImp _ _ v hg hg,identityCodeValid _ v hg⟩
    | there h' =>
      have hp:=h
      simp only [deduce,Good]
      exact ⟨⟨validImp _ _ v hp (validImp _ _ v hg hp),k1ProofValid _ _ v hp hg⟩, hp,validImp _ _ v hg hp⟩
  | raw p c =>
    simp only [deduce,Good]
    exact ⟨⟨validImp _ _ v h.1 (validImp _ _ v hg h.1),k1ProofValid _ _ v h.1 hg⟩,h,validImp _ _ v hg h.1⟩
  | @mp p q d e ih jh =>
    have hp:=e.formValid v h.2.1
    have hq:=h.2.2
    have hgp:=validImp _ _ v hg hp
    have hgq:=validImp _ _ v hg hq
    have hh:=validImp _ _ v hg (validImp _ _ v hp hq)
    simp only [deduce,Good]
    exact ⟨⟨⟨validImp _ _ v hh (validImp _ _ v hgp hgq),k2ProofValid _ _ _ v hg hp hq⟩,ih h.1,validImp _ _ v hgp hgq⟩,jh h.2.1,hgq⟩

def CodeDeriv.close {p:PR k}:CodeDeriv [] p→PR k
  | .hyp h => nomatch h
  | .raw _ c => c
  | .mp (p:=p') d e => mpProof p' p d.close e.close

theorem CodeDeriv.closeValid {p:PR k}(d:CodeDeriv [] p)(v:Fin k→M)(h:d.Good v):VProof (eval d.close v) (eval p v) := by
  induction d with
  | hyp h'=>nomatch h'
  | raw=>exact h.2
  | mp d e ih jh=>exact mpProofValid _ _ _ _ v (ih h.1) (jh h.2.1) h.2.2
#print axioms CodeDeriv.deduceGood
#print axioms CodeDeriv.closeValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
