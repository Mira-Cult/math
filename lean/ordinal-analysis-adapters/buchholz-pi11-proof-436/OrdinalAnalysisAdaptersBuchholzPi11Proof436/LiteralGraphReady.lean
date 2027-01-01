import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphClausePRA
import ParameterFreeReadersCoding.PRGraphRecursion
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource

def PRAReady (history : PR 2) (op : PR 3) {B : Bank} {truth : Nat→List Nat→Bool} {Δ : Sequent}
    (d : StandardProof B truth Δ) : Prop := ∀ A∈d.atomicRoster,ClauseProof history op A

namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem cast {Γ Δ : Sequent} (e : Γ=Δ) (d : StandardProof B truth Γ) (h : PRAReady history op d) :
    PRAReady history op (e ▸ d) := by subst Δ; exact h

theorem castType {Γ Δ : Sequent} (e : Γ=Δ)
    (he : StandardProof B truth Γ=StandardProof B truth Δ) (d : StandardProof B truth Γ)
    (h : PRAReady history op d) : PRAReady history op (_root_.cast he d) := by
  subst Δ
  exact h

theorem weaken {Γ Δ : Sequent} (e : Γ.Sub Δ) (d : StandardProof B truth Γ)
    (h : PRAReady history op d) : PRAReady history op (.weaken e d) := h

theorem cut (Γ : Sequent) (A : Formula) (d : StandardProof B truth (A::Γ))
    (e : StandardProof B truth (A.neg::Γ)) (hd : PRAReady history op d) (he : PRAReady history op e) :
    PRAReady history op (.cut Γ A d e) := fun a ha=>
  (List.mem_append.mp ha).elim (hd a) (he a)

theorem all (Γ : Sequent) (A : Formula) (d : StandardProof B truth (A::Γ.map (Formula.rename Nat.succ)))
    (hd : PRAReady history op d) : PRAReady history op (.all Γ A d) := hd

theorem ex (Γ : Sequent) (A : Formula) (t : NTerm) (d : StandardProof B truth (A.at t::Γ))
    (hd : PRAReady history op d) : PRAReady history op (.ex Γ A t d) := hd

theorem identity (A : Formula) : PRAReady history op (StandardProof.identity (B:=B) (truth:=truth) A) := by
  intro a ha; contradiction

theorem ind (A : Formula) (t : NTerm) : PRAReady history op (StandardProof.ind (B:=B) (truth:=truth) A t) := by
  intro a ha; contradiction

theorem atomic (Γ : Sequent) (ha : ∀ A∈Γ,A.arithmeticLiteral)
    (ht : ∀ env,∃ s args b,Formula.arith s args b∈Γ ∧ truth s (args.map (NTerm.eval env))=b)
    (h : ClauseProof history op Γ) :
    PRAReady history op (.arithmeticClause (B:=B) Γ ha ht) := by
  intro a ha'
  have he:a=Γ:=by simpa [StandardProof.atomicRoster] using ha'
  subst a
  exact h

theorem graphAxiom {n : Nat} (parity : GraphParity truth) (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (v : NTerm)
    (eqn : ∀ env,v.eval env=p.eval (fun i=>(xs.map (NTerm.eval env))[i.val]?.getD 0))
    (h : ClauseProof history op [graphAtom p xs v]) :
    PRAReady history op (_root_.ParameterFreeReaders.Buchholz.ID.PRSource.graphAxiom (B:=B) parity p xs hxs v eqn) := by
  intro a ha
  have he:a=[graphAtom p xs v]:=by simpa [PRSource.graphAxiom,StandardProof.atomicRoster,graphAtom] using ha
  subst a
  exact h

theorem introGraph {n : Nat} (p : PR n) (xs : List NTerm) (v : NTerm) (Γ : Sequent)
    (d : StandardProof B truth (graphAtom p xs v::Γ)) (hd : PRAReady history op d) :
    PRAReady history op (PRSource.introGraph p xs v Γ d) := by
  unfold PRSource.introGraph
  apply PRAReady.ex
  -- The input is cast along the proved exact graphAt formula.
  apply PRAReady.castType (e:=by rw [graphAt]) _ d hd

theorem bindGraph {n : Nat} (p : PR n) (xs : List NTerm) (Γ : Sequent)
    (h : StandardProof B truth (total p xs::Γ))
    (k : StandardProof B truth ((graphAtom p (xs.map (NTerm.rename Nat.succ)) (.var 0)).neg::
      Γ.map (Formula.rename Nat.succ))) (hh : PRAReady history op h) (hk : PRAReady history op k) :
    PRAReady history op (PRSource.bindGraph p xs Γ h k) :=
  PRAReady.cut _ _ _ _ hh hk

theorem bindGraphClosed {n : Nat} (p : PR n) (xs : List NTerm) (Γ : Sequent)
    (h : StandardProof B truth [total p xs])
    (k : StandardProof B truth ((graphAtom p (xs.map (NTerm.rename Nat.succ)) (.var 0)).neg::
      Γ.map (Formula.rename Nat.succ))) (hh : PRAReady history op h) (hk : PRAReady history op k) :
    PRAReady history op (PRSource.bindGraphClosed p xs Γ h k) := by
  unfold PRSource.bindGraphClosed
  exact bindGraph _ _ _ _ _ hh hk

theorem bindGraphFns {n : Nat} (m : Nat) (ps : Fin m→PR n) (xs : List NTerm) (hxs : xs.length=n)
    (Γ : Sequent) (totals : ∀ i,∀ z : List NTerm,z.length=n→StandardProof B truth [total (ps i) z])
    (k : StandardProof B truth (graphContext (List.ofFn ps) xs Γ))
    (ht : ∀ i z hz,PRAReady history op (totals i z hz)) (hk : PRAReady history op k) :
    PRAReady history op (PRSource.bindGraphFns m ps xs hxs Γ totals k) := by
  induction m generalizing xs Γ with
  | zero=>
    unfold PRSource.bindGraphFns
    apply PRAReady.castType (e:=by simp [List.ofFn_zero,graphContext]) (by simp [List.ofFn_zero,graphContext]) k hk
  | succ m ih=>
    unfold PRSource.bindGraphFns
    apply bindGraphClosed _ _ _ _ _ (ht _ _ _)
    apply ih
    · exact fun i z hz=>ht i.succ z hz
    · apply PRAReady.castType (e:=by simp only [List.ofFn_succ,graphContext];rfl) _ k hk

end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
