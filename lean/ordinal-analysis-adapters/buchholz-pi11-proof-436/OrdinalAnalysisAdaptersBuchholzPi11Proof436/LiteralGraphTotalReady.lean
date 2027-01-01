import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphReady
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem zeroTotal {n : Nat} (parity : GraphParity truth) (xs : List NTerm) (hxs : xs.length=n) :
    PRAReady history op (PRSource.zeroTotal (B:=B) parity xs hxs) := by
  unfold PRSource.zeroTotal
  exact introGraph _ _ _ _ _ (graphAxiom _ _ _ _ _ _ (graphZeroClausePRA history op xs hxs))

theorem succTotal (parity : GraphParity truth) (xs : List NTerm) (hxs : xs.length=1) :
    PRAReady history op (PRSource.succTotal (B:=B) parity xs hxs) := by
  unfold PRSource.succTotal
  exact introGraph _ _ _ _ _ (graphAxiom _ _ _ _ _ _ (graphSuccClausePRA history op xs hxs))

theorem projTotal {n : Nat} (parity : GraphParity truth) (i : Fin n) (xs : List NTerm)
    (hxs : xs.length=n) : PRAReady history op (PRSource.projTotal (B:=B) parity i xs hxs) := by
  unfold PRSource.projTotal
  exact introGraph _ _ _ _ _ (graphAxiom _ _ _ _ _ _ (graphProjClausePRA history op i xs hxs))

theorem recZeroClause {n : Nat} (parity : GraphParity truth) (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) :
    PRAReady history op (PRSource.recZeroClause (B:=B) parity b s xs hxs y) := by
  unfold PRSource.recZeroClause
  exact atomic _ _ _ (graphRecZeroClausePRA history op b s xs hxs y)

theorem recSuccClause {n : Nat} (parity : GraphParity truth) (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n) (k r y : NTerm) :
    PRAReady history op (PRSource.recSuccClause (B:=B) parity b s xs hxs k r y) := by
  unfold PRSource.recSuccClause
  exact atomic _ _ _ (graphRecSuccClausePRA history op b s xs hxs k r y)

theorem compositionClause {n m : Nat} (parity : GraphParity truth) (f : PR m) (args : Fin m→PR n)
    (xs vals : List NTerm) (hxs : xs.length=n) (hvals : vals.length=m) (y : NTerm) :
    PRAReady history op (PRSource.compositionClause (B:=B) parity f args xs vals hxs hvals y) := by
  unfold PRSource.compositionClause
  exact atomic _ _ _ (graphCompositionClausePRA history op f args xs vals hxs hvals y)

theorem recBaseTotal {n : Nat} (parity : GraphParity truth) (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n)
    (hb : ∀ z : List NTerm,z.length=n→StandardProof B truth [total b z])
    (ready : ∀ z hz,PRAReady history op (hb z hz)) :
    PRAReady history op (PRSource.recBaseTotal parity b s xs hxs hb) := by
  unfold PRSource.recBaseTotal
  apply bindGraphClosed _ _ _ _ _ (ready _ _)
  apply weaken
  apply introGraph
  exact recZeroClause _ _ _ _ _ _

theorem recStepTotal {n : Nat} (parity : GraphParity truth) (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n) (k : NTerm)
    (hs : ∀ z : List NTerm,z.length=n+2→StandardProof B truth [total s z])
    (ready : ∀ z hz,PRAReady history op (hs z hz)) :
    PRAReady history op (PRSource.recStepTotal parity b s xs hxs k hs) := by
  unfold PRSource.recStepTotal
  apply bindGraph
  · exact weaken _ _ (identity _)
  · apply bindGraphClosed _ _ _ _ _ (ready _ _)
    apply weaken
    apply introGraph
    exact recSuccClause _ _ _ _ _ _ _ _

theorem disjunction (Γ : Sequent) (A D : Formula) (p : StandardProof B truth (A::D::Γ))
    (hp : PRAReady history op p) : PRAReady history op (StandardProof.disjunction Γ A D p) := by
  unfold StandardProof.disjunction
  exact hp

theorem inductionTotal (F : Formula) (t : NTerm)
    (base : StandardProof B truth [F.at (.num 0)])
    (step : StandardProof B truth [F.neg,F.shiftParams.at (.succ (.var 0))])
    (hb : PRAReady history op base) (hs : PRAReady history op step) :
    PRAReady history op (PRSource.inductionTotal F t base step) := by
  unfold PRSource.inductionTotal
  apply cut
  · exact cut _ _ _ _ (weaken _ _ hb) (ind _ _)
  · apply weaken
    apply castType (e:=by simp [Formula.inductionFailure,Formula.neg,Formula.neg_neg])
    apply all
    exact disjunction _ _ _ _ hs

theorem recTotal {n : Nat} (parity : GraphParity truth) (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n+1)
    (hb : ∀ z : List NTerm,z.length=n→StandardProof B truth [total b z])
    (hs : ∀ z : List NTerm,z.length=n+2→StandardProof B truth [total s z])
    (rb : ∀ z hz,PRAReady history op (hb z hz))
    (rs : ∀ z hz,PRAReady history op (hs z hz)) :
    PRAReady history op (PRSource.recTotal parity b s xs hxs hb hs) := by
  cases xs with
  | nil=>simp at hxs
  | cons k xs=>
    unfold PRSource.recTotal
    apply castType (e:=by simp [recTemplateAt])
    apply inductionTotal
    · apply castType (e:=by rw [recTemplateAt])
      exact recBaseTotal _ _ _ _ _ _ rb
    · apply castType (e:=by rw [recTemplateSucc];rfl)
      exact recStepTotal _ _ _ _ _ _ _ rs

theorem compTotal {n m : Nat} (parity : GraphParity truth) (f : PR m) (args : Fin m→PR n)
    (xs : List NTerm) (hxs : xs.length=n)
    (hf : ∀ z : List NTerm,z.length=m→StandardProof B truth [total f z])
    (hargs : ∀ i,∀ z : List NTerm,z.length=n→StandardProof B truth [total (args i) z])
    (rf : ∀ z hz,PRAReady history op (hf z hz))
    (ra : ∀ i z hz,PRAReady history op (hargs i z hz)) :
    PRAReady history op (PRSource.compTotal parity f args xs hxs hf hargs) := by
  unfold PRSource.compTotal
  apply bindGraphFns _ _ _ _ _ _ _ ra
  apply bindGraphClosed _ _ _ _ _ (rf _ _)
  apply weaken
  apply introGraph
  apply weaken
  exact compositionClause _ _ _ _ _ _ _ _

theorem prGraphTotal (parity : GraphParity truth) {n : Nat} (p : PR n) (xs : List NTerm) (hxs : xs.length=n) :
    PRAReady history op (PRSource.prGraphTotal (B:=B) parity p xs hxs) := by
  induction p generalizing xs with
  | zero=>exact zeroTotal parity xs hxs
  | succ=>exact succTotal parity xs hxs
  | proj i=>exact projTotal parity i xs hxs
  | comp f args ih jh=>exact compTotal parity f args xs hxs _ _ ih jh
  | recN b s ih jh=>exact recTotal parity b s xs hxs _ _ ih jh

#print axioms prGraphTotal
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
