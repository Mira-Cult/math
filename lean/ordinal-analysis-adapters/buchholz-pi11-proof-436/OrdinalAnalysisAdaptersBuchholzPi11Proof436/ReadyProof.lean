import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOraclePrefixBase
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveRelative

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.ND.ReadyProof
open Candidates Aperture.Bridge
abbrev D (B:Bank)(history:PR 2)(op:PR 3)(Γ:Sequent)(F:Formula) :=
  {d : Candidates.ND.Derives B (runtimeTruth history op) Γ F // PRAReady history op d}
abbrev S (B:Bank)(history:PR 2)(op:PR 3)(Γ:Sequent) :=
  {d:StandardProof B (runtimeTruth history op) Γ // PRAReady history op d}
variable {B:Bank}{history:PR 2}{op:PR 3}{Γ Δ:Sequent}{p q r:Formula}

def hyp (h:p∈Γ):D B history op Γ p:=⟨Candidates.ND.hyp h,Candidates.ND.hyp_ready h history op⟩
def weaken (h:Γ.Sub Δ)(d:D B history op Γ p):D B history op Δ p:=
  ⟨Candidates.ND.weaken h d.val,Candidates.ND.weaken_ready h d.val history op d.property⟩
def impIntro (d:D B history op (p::Γ) q):D B history op Γ (Candidates.ND.imp p q):=
  ⟨Candidates.ND.impIntro d.val,Candidates.ND.impIntro_ready d.val history op d.property⟩
def impElim (f:D B history op Γ (Candidates.ND.imp p q))(a:D B history op Γ p):D B history op Γ q:=
  ⟨Candidates.ND.impElim f.val a.val,Candidates.ND.impElim_ready f.val a.val history op f.property a.property⟩
def andIntro (a:D B history op Γ p)(b:D B history op Γ q):D B history op Γ (.conj p q):=
  ⟨Candidates.ND.andIntro a.val b.val,Candidates.ND.andIntro_ready a.val b.val history op a.property b.property⟩
def andLeft (d:D B history op Γ (.conj p q)):D B history op Γ p:=
  ⟨Candidates.ND.andLeft d.val,Candidates.ND.andLeft_ready d.val history op d.property⟩
def andRight (d:D B history op Γ (.conj p q)):D B history op Γ q:=
  ⟨Candidates.ND.andRight d.val,Candidates.ND.andRight_ready d.val history op d.property⟩
def orLeft (d:D B history op Γ p):D B history op Γ (.disj p q):=
  ⟨Candidates.ND.orLeft d.val,Candidates.ND.orLeft_ready d.val history op d.property⟩
def orRight (d:D B history op Γ q):D B history op Γ (.disj p q):=
  ⟨Candidates.ND.orRight d.val,Candidates.ND.orRight_ready d.val history op d.property⟩
def orElim (d:D B history op Γ (.disj p q))(a:D B history op (p::Γ) r)
    (b:D B history op (q::Γ) r):D B history op Γ r:=
  ⟨Candidates.ND.orElim d.val a.val b.val,Candidates.ND.orElim_ready d.val a.val b.val history op d.property a.property b.property⟩
def allIntro (d:D B history op (Γ.map (Formula.rename Nat.succ)) p):D B history op Γ (.all p):=
  ⟨Candidates.ND.allIntro d.val,Candidates.ND.allIntro_ready d.val history op d.property⟩
def allElim (t:NTerm)(d:D B history op Γ (.all p)):D B history op Γ (p.at t):=
  ⟨Candidates.ND.allElim t d.val,Candidates.ND.allElim_ready t d.val history op d.property⟩
def existsIntro (t:NTerm)(d:D B history op Γ (p.at t)):D B history op Γ (.ex p):=
  ⟨Candidates.ND.existsIntro t d.val,Candidates.ND.existsIntro_ready t d.val history op d.property⟩
def existsElim (d:D B history op Γ (.ex p))(e:D B history op (p::Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)):D B history op Γ q:=
  ⟨Candidates.ND.existsElim d.val e.val,Candidates.ND.existsElim_ready d.val e.val history op d.property e.property⟩
def theoremIn (d:S B history op [p]):D B history op Γ p:=
  ⟨Candidates.ND.theoremIn d.val,Candidates.ND.theoremIn_ready d.val history op d.property⟩
def contradiction (a:D B history op Γ p)(b:D B history op Γ p.neg):D B history op Γ q:=
  ⟨Candidates.ND.contradiction a.val b.val,Candidates.ND.contradiction_ready a.val b.val history op a.property b.property⟩
def useSequent (as:Sequent)(d:S B history op (q::as.map Formula.neg))(h:∀ a∈as,D B history op Γ a):D B history op Γ q:=
  ⟨Candidates.useSequent as d.val (fun a ha=>(h a ha).val),
   Candidates.useSequent_ready as d.val (fun a ha=>(h a ha).val) history op d.property (fun a ha=>(h a ha).property)⟩
def em (Γ:Sequent)(A:Formula):D B history op Γ (.disj A A.neg):=
  ⟨Candidates.em Γ A,by apply em_ready⟩
def wrap (d:Candidates.ND.Derives B (runtimeTruth history op) Γ p)
    (h:PRAReady history op d):D B history op Γ p:=⟨d,h⟩
def wrapS (d:StandardProof B (runtimeTruth history op) Γ)(h:PRAReady history op d):S B history op Γ:=⟨d,h⟩
end ParameterFreeReaders.Buchholz.ID.ND.ReadyProof
