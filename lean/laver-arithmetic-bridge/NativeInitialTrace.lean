import NativeHRootStock
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
noncomputable section
variable {B : Base}

theorem ccompSuccessor (C : Nat) (t u : Q B) (hc : CComp C t) (hs : CStep t u) : CComp C u := by
  let P (t : Q B) := CComp C t ∧ ∀ u : Q B, CStep t u → CComp C u
  have hp : Predicate B P := by
    apply Form.conj
    · exact witnessRelComp (canonicalCompRelation B) (root.next _) (Atom.fixed (.set .nat) C).old
        (Aperture.Names.Mixed.Numerics.Term.here B _)
    · apply allQ
      apply Form.arr
      · exact (canonicalCompRelation B).stepWitness ((root.next _).next _)
          (Aperture.Names.Mixed.Numerics.Term.here B base).old (Aperture.Names.Mixed.Numerics.Term.here B _)
      · exact witnessRelComp (canonicalCompRelation B) ((root.next _).next _) (Atom.fixed (.set .nat) C).old.old
          (Aperture.Names.Mixed.Numerics.Term.here B _)
  have H := relCompInduct (canonicalCompRelation B) C P hp
    (fun t hv hm => ⟨relCompValue (canonicalCompRelation B) C t hv hm,
      fun u h => False.elim (valueNoTaskStep t hv.2 u h.2.2)⟩)
    (fun t hs ih => ⟨relCompStep (canonicalCompRelation B) C t hs (fun v hv => (ih v hv).1),
      fun v hv => (ih v hv).1⟩) t hc
  exact H.2 u hs

theorem modelUnaryLit (p : PR 1) (n : Nat) :
    Aperture.PRA.at1 p (Aperture.PRA.lit n : Q B) = Aperture.PRA.lit (unary p n) := by
  have e := evalLiteral (X:=Q B) p (Aperture.Bridge.cons n Fin.elim0)
  rw [litCons] at e
  have e0 : (fun j : Fin 0 => (Aperture.PRA.lit (Fin.elim0 j):Q B)) = Fin.elim0 := by
    funext j; exact Fin.elim0 j
  rw [e0] at e
  exact e

/-- A literal finite accepted canonical source receipt, with exact
historical numeric fields. No semantic typing premise is hidden here. -/
def LiteralSourceStep (q u : Nat) : Prop :=
  ∃ c : Nat, unary (syntaxFlagPR .source) c = 1 ∧ unary sourceRelPR c = 1 ∧
    unary leftPR c = q ∧ unary leftPR (unary rightPR c) = u

theorem literalSourceStepModel (q u : Nat) (hs : LiteralSourceStep q u) :
    CanonicalSourceEdge (Aperture.PRA.lit q : Q B) (Aperture.PRA.lit u) := by
  obtain ⟨c,hc,h,hq,hu⟩ := hs
  refine ⟨Aperture.PRA.lit c,?_,?_,?_,?_⟩
  · unfold Canon flagN
    rw [modelUnaryLit,hc]; rfl
  · rw [modelUnaryLit,h]; rfl
  · unfold l
    rw [modelUnaryLit,hq]
  · unfold l r
    rw [modelUnaryLit,modelUnaryLit,hu]

inductive LiteralSourceTrace : Nat → Nat → Prop where
  | nil (q : Nat) : LiteralSourceTrace q q
  | step {q u v : Nat} : LiteralSourceStep q u → LiteralSourceTrace u v → LiteralSourceTrace q v

theorem literalTracePreserves (C q u : Nat) (ht : LiteralSourceTrace q u)
    (hc : CComp (B:=B) C (Aperture.PRA.lit q)) : CComp (B:=B) C (Aperture.PRA.lit u) := by
  induction ht with
  | nil q => exact hc
  | step h hh ih =>
    exact ih (ccompSuccessor C _ _ hc (canonicalEdgeStep _ _ (literalSourceStepModel _ _ h)))

/-- Every actual accepted finite initial normalization trace (and even
any finite canonical accepted source trace) preserves the same-grade
upper bound for its final code. The initial quiet code may thus be
provided as the fixed historical checker receipt, not recomputed by
a source theory. -/
theorem hRootTraceStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term) (a : HType)
    (ht : HTyped k (fun _ => 0) [] t a) (hscope : tmScoped 0 0 t)
    (q : Nat) (htrace : LiteralSourceTrace (tmCode t) q) (qu : PR 1) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (beforeCodePR (canonicalI qu) q))]⟩ := by
  apply (iffStock _ hk).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  obtain ⟨C,hC⟩ := hRootRelated B t a ht hscope
  exact ccompToLiteralOrder qu q C (literalTracePreserves C _ _ htrace hC)

#print axioms ccompSuccessor
#print axioms literalTracePreserves
#print axioms hRootTraceStock
end
end NativeLongAsk.FinitePlan.Numeric
