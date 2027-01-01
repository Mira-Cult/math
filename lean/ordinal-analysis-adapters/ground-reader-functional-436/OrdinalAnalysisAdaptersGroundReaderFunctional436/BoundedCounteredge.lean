import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLFiniteElimination
import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryReader
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Ground.Elementary.Functional Ground.RelativeFrontend Ground.Small.Op
open Aperture.Bridge Aperture.Code

theorem strongBindEnv {Γ : List Ty} (xs : List Ty) {ρ δ : DEnv Γ} {v w : Values xs}
    (h : StrongEnv ρ δ) (hvw : StrongValues v w) :
    StrongEnv (bindEnv xs ρ v) (bindEnv xs δ w) := by
  induction xs generalizing Γ with
  | nil=>exact h
  | cons a as ih=>
    cases v with
    | cons t ts=>
      cases w with
      | cons s ss=>exact ih (strongEnvExtend h hvw.1) hvw.2

/-- Reinterpret the actual closed elementary term against the
computable nondecreasing envelope of the raw stream. Translation is
literal RPR oracle substitution, not a new evaluator. -/
def atEnvelope (t : Term [] .nat) : Term [] .nat :=
  fromRPR .ask (withOracle envelope (emit t)) Fin.elim0

theorem atEnvelopeDen (t : Term [] .nat) (f : Nat→Nat) :
    (atEnvelope t).den f emptyD=t.den (val envelope f) emptyD := by
  unfold atEnvelope
  rw [fromRPR_den,withOracleExact]
  have eq : (fun i : Fin 0=>(Fin.elim0 i : Term [] .nat).den f emptyD)=(Fin.elim0 : Fin 0→Nat) := funext (fun i=>Fin.elim0 i)
  rw [eq]
  exact emitExact t _

/-- The scan uses the raw stream even though the supplied bound can be
computed against the envelope. It retains a tested counteredge whenever
one has occurred; every loop is a genuine numeric bounded recursion. -/
def scanStep (p : PR 2) : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (Term.choose .nat
    (bin eqTest (bin p (.app .ask (.app .succ (.var .here))) (.app .ask (.var .here)))
      (WKLFinite.oneNat _))
    (.var (.there .here)) (.var .here)))

theorem scanStepDen (p : PR 2) (f : Nat→Nat) (a i : Nat) :
    (scanStep p).den f emptyD a i=if test p (f (i+1)) (f i)=1 then a else i := by
  unfold scanStep
  change (Term.choose .nat
    (bin eqTest (bin p (.app .ask (.app .succ (.var .here))) (.app .ask (.var .here))) (WKLFinite.oneNat _))
    (.var (.there .here)) (.var .here)).den f
      (extendD (A:=.nat) (extendD (A:=.nat) emptyD a) i)=_
  rw [Term.choose_den,bin_den,bin_den]
  change (if test eqTest (test p (f (i+1)) (f i)) 1=0 then a else i)=_
  simp [eqTestExact]

def scanBounded (p : PR 2) (bound : Term [] .nat) : Term [] .nat :=
  .recN (.app .succ bound) .zero (scanStep p)

theorem scanBoundedSound (p : PR 2) (bound : Term [] .nat) (f : Nat→Nat)
    (h : ∃ i≤bound.den f emptyD,Source.failure p f i) :
    Source.failure p f ((scanBounded p bound).den f emptyD) := by
  let a (n : Nat) := Nat.rec (motive:=fun _=>Nat) 0 (fun i z=>(scanStep p).den f emptyD z i) n
  have aux : ∀ n,(∃ i<n,Source.failure p f i)→Source.failure p f (a n) := by
    intro n
    induction n with
    | zero=>intro h; obtain ⟨i,hi,_⟩:=h; omega
    | succ n ih=>
      intro h
      obtain ⟨i,hi,hfail⟩:=h
      change Source.failure p f ((scanStep p).den f emptyD (a n) n)
      rw [scanStepDen]
      by_cases testok : test p (f (n+1)) (f n)=1
      · rw [ite_eq_left testok]
        apply ih
        have hn : i<n := by
          by_cases e:i=n
          · subst i; exact False.elim (hfail testok)
          · omega
        exact ⟨i,hn,hfail⟩
      · rw [ite_eq_right testok]
        exact testok
  obtain ⟨i,hi,hfail⟩:=h
  exact aux (bound.den f emptyD+1) ⟨i,Nat.lt_succ_of_le hi,hfail⟩

namespace WKLFinite
open Ground.Negative.WKLSimple

abbrev WContext := bindCtx (contextWitness [simpleSentence]) []
noncomputable def actualEnv : DEnv WContext :=
  bindEnv (contextWitness [simpleSentence]) emptyD contextWitnessValue

/-- A closed elementary term giving the pointwise numerical majorant
of any actual witness-extraction term with the common WKL premise
tuple as free variables. -/
def boundTerm (t : Term WContext .nat) : Term [] .nat :=
  Pack.callOne (contextWitness [simpleSentence])
    (t.major.abstract (contextWitness [simpleSentence]) []) (contextMajorant [])

theorem boundTermSound (t : Term WContext .nat) (f : Nat→Nat) :
    t.den f actualEnv≤(boundTerm t).den (val envelope f) emptyD := by
  unfold boundTerm actualEnv
  rw [Pack.den_callOne,Term.abstract_den]
  exact (t.strongMajor f (val envelope f) (envelopeStrong f) _ _
    (strongBindEnv (Γ:=[]) (ρ:=emptyD) (δ:=emptyD) (contextWitness [simpleSentence]) (fun {_} i=>nomatch i)
      (contextMajorantStrong (val envelope f) emptyD))).1

def eliminateCounteredge (p : PR 2) (t : Term WContext .nat) : Term [] .nat :=
  scanBounded p (atEnvelope (boundTerm t))

theorem eliminateCounteredgeSound (p : PR 2) (t : Term WContext .nat)
    (h : ∀ f,Source.failure p f (t.den f actualEnv)) :
    Witness p (eliminateCounteredge p t) := by
  intro f
  apply scanBoundedSound
  exact ⟨t.den f actualEnv,by rw [atEnvelopeDen]; exact boundTermSound t f,h f⟩

#print axioms boundTerm
#print axioms boundTermSound
#print axioms eliminateCounteredge
#print axioms eliminateCounteredgeSound
end WKLFinite
end Ground.Elementary
