import PRALogic.ProofDecode

/-! Constructive certificate assembly. A selected real PRA rule generates
exactly the finite premise roster and its Boolean side-condition goal.
Unlike metatheoretic existence/choice, assembling supplied child data
returns a concrete executable proof tree and numeric certificate. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates

structure Checked (j : Judgment) where
  proof : Proof
  accepted : Accepted proof j

def Checked.assemble (r : Rule) (side : r.side = true)
    (children : (i : Fin r.premises.length) → Checked (r.premises.get i)) : Checked r.conclusion :=
  ⟨.node r (fun i => (children i).proof),.node r _ side (fun i => (children i).accepted)⟩

theorem Checked.check_true {j : Judgment} (p : Checked j) : check p.proof j = true :=
  (check_exact _ _).mpr p.accepted

def Checked.code {j : Judgment} (p : Checked j) : Nat := p.proof.code

def Checked.request {j : Judgment} (p : Checked j) : Nat := Aperture.Batch.encode p.code (JudgCode j)

theorem Checked.raw_check_true {j : Judgment} (p : Checked j) : rawCheck p.request = true :=
  (rawCheck_exact _).mpr ⟨p.proof,j,rfl,p.accepted⟩

theorem Checked.derives {j : Judgment} (p : Checked j) : j.derivable := p.accepted.sound

def Checked.refl (Γ : List Fm) (t : Tm) : Checked ⟨Γ,.eq t t⟩ :=
  assemble (.refl Γ t) rfl (fun i => Fin.elim0 i)

def Checked.hyp (Γ : List Fm) (p : Fm) (h : p ∈ Γ) : Checked ⟨Γ,p⟩ :=
  assemble (.hyp Γ p) ((includes_exact _ _).mpr h) (fun i => Fin.elim0 i)

def Checked.impI (Γ : List Fm) (p q : Fm) (d : Checked ⟨p::Γ,q⟩) : Checked ⟨Γ,.imp p q⟩ :=
  assemble (.impI Γ p q) rfl (fun i => Fin.cases d (fun j => Fin.elim0 j) i)

def Checked.impE (Γ : List Fm) (p q : Fm) (d : Checked ⟨Γ,.imp p q⟩) (e : Checked ⟨Γ,p⟩) : Checked ⟨Γ,q⟩ :=
  assemble (.impE Γ p q) rfl (fun i => Fin.cases d (fun j => Fin.cases e (fun k => Fin.elim0 k) j) i)

def Checked.induction (Γ : List Fm) (p : Fm) (t : Tm) (k : Nat) (fresh : cut Γ p ≤ k)
    (base : Checked ⟨Γ,p.plug .zero⟩)
    (step : Checked ⟨p.plug (.var k)::Γ,p.plug (.succ (.var k))⟩) : Checked ⟨Γ,p.plug t⟩ :=
  assemble (.induction Γ p t k) (decide_eq_true fresh)
    (fun i => Fin.cases base (fun j => Fin.cases step (fun k => Fin.elim0 k) j) i)

/-- The data (including source code and exact checked premises) flows
through the logical argument; no noncomputable host reification. -/
def Checked.identity (Γ : List Fm) (p : Fm) : Checked ⟨Γ,.imp p p⟩ :=
  Checked.impI Γ p p (Checked.hyp (p::Γ) p (List.mem_cons_self ..))

#print axioms Checked.raw_check_true
#print axioms Checked.derives
#print axioms Checked.identity
end Aperture.PRA.Object.Certificates
