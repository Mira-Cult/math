import PRALogic.Quantified
import PRALogic.Certificates
import PRALogic.CompactProofCodec

/-! Independently checkable finite proof trees for the quantified PRA shell.
All matrix leaves are checked by the original quantifier-free certificate
checker. Quantifier introduction uses exactly the shifted context; there is
no unchecked arithmetic leaf or additional induction rule. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Quantified.Certificates
open Object
abbrev MatrixProof := Object.Certificates.Proof

local instance : DecidableEq Fm := fun p q =>
  if h : Object.Certificates.Compact.fmEq p q = true then
    isTrue ((Object.Certificates.Compact.fmEqExact p q).mp h)
  else isFalse (fun e => h ((Object.Certificates.Compact.fmEqExact p q).mpr e))

deriving instance DecidableEq for Formula

structure Judgment where
  context : List Formula
  conclusion : Formula
  deriving DecidableEq

def judgmentEqual (a b : Judgment) : Bool := decide (a = b)
theorem judgmentEqual_exact (a b : Judgment) : judgmentEqual a b = true ↔ a = b := decide_eq_true_iff

def Judgment.derivable (j : Judgment) : Prop := Derives j.context j.conclusion

inductive Rule where
  | hyp (Γ : List Formula) (p : Formula)
  | matrix (Γ : List Formula) (Δ : List Fm) (p : Fm) (c : MatrixProof)
  | packedMatrix (Γ : List Formula) (Δ : List Fm) (p : Fm) (tokens : List Nat)
  | impI (Γ : List Formula) (p q : Formula)
  | impE (Γ : List Formula) (p q : Formula)
  | allI (Γ : List Formula) (p : Formula)
  | allE (Γ : List Formula) (p : Formula) (t : Tm)
  | exI (Γ : List Formula) (p : Formula) (t : Tm)
  | exE (Γ : List Formula) (p q : Formula)
  | classical (Γ : List Formula) (p : Formula)
  | botE (Γ : List Formula) (p : Formula)

def Rule.conclusion : Rule → Judgment
  | .hyp Γ p | .classical Γ p | .botE Γ p => ⟨Γ,p⟩
  | .matrix Γ _ p _ | .packedMatrix Γ _ p _ => ⟨Γ,.matrix p⟩
  | .impI Γ p q => ⟨Γ,.imp p q⟩
  | .impE Γ _ q | .exE Γ _ q => ⟨Γ,q⟩
  | .allI Γ p => ⟨Γ,.all p⟩
  | .allE Γ p t => ⟨Γ,p.plug t⟩
  | .exI Γ p _ => ⟨Γ,.ex p⟩

def Rule.premises : Rule → List Judgment
  | .hyp _ _ => []
  | .matrix Γ Δ _ _ | .packedMatrix Γ Δ _ _ => Δ.map (fun q => ⟨Γ,.matrix q⟩)
  | .impI Γ p q => [⟨p::Γ,q⟩]
  | .impE Γ p q => [⟨Γ,.imp p q⟩,⟨Γ,p⟩]
  | .allI Γ p => [⟨shifted Γ,p⟩]
  | .allE Γ p _ => [⟨Γ,.all p⟩]
  | .exI Γ p t => [⟨Γ,p.plug t⟩]
  | .exE Γ p q => [⟨Γ,.ex p⟩,⟨p::shifted Γ,q.shift⟩]
  | .classical Γ p => [⟨p.neg::Γ,.bot⟩]
  | .botE Γ _ => [⟨Γ,.bot⟩]

def Rule.side : Rule → Bool
  | .hyp Γ p => decide (p ∈ Γ)
  | .matrix _ Δ p c => Object.Certificates.check c ⟨Δ,p⟩
  | .packedMatrix _ Δ p ts => Object.Certificates.Compact.tokenCheckFor ts ⟨Δ,p⟩
  | _ => true

theorem Rule.sound (r : Rule) (ok : r.side = true)
    (h : ∀ p ∈ r.premises, p.derivable) : r.conclusion.derivable := by
  cases r with
  | hyp Γ p => exact .hyp (of_decide_eq_true ok)
  | matrix Γ Δ p c =>
    apply Derives.matrixRule (Object.Certificates.Accepted.sound
      ((Object.Certificates.check_exact c ⟨Δ,p⟩).mp ok))
    intro q hq
    exact h ⟨Γ,.matrix q⟩ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  | packedMatrix Γ Δ p ts =>
    apply Derives.matrixRule (Object.Certificates.Compact.tokenCheckForSound ts ⟨Δ,p⟩ ok)
    intro q hq
    exact h ⟨Γ,.matrix q⟩ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  | impI Γ p q => exact .impI (h ⟨p::Γ,q⟩ (by simp [Rule.premises]))
  | impE Γ p q => exact .impE (h ⟨Γ,.imp p q⟩ (by simp [Rule.premises])) (h ⟨Γ,p⟩ (by simp [Rule.premises]))
  | allI Γ p => exact .allI (h ⟨shifted Γ,p⟩ (by simp [Rule.premises]))
  | allE Γ p t => exact .allE (h ⟨Γ,.all p⟩ (by simp [Rule.premises])) t
  | exI Γ p t => exact .exI t (h ⟨Γ,p.plug t⟩ (by simp [Rule.premises]))
  | exE Γ p q => exact .exE (h ⟨Γ,.ex p⟩ (by simp [Rule.premises])) (h ⟨p::shifted Γ,q.shift⟩ (by simp [Rule.premises]))
  | classical Γ p => exact .classical (h ⟨p.neg::Γ,.bot⟩ (by simp [Rule.premises]))
  | botE Γ p => exact .botE (h ⟨Γ,.bot⟩ (by simp [Rule.premises]))

inductive Proof where
  | node (r : Rule) (children : Fin r.premises.length → Proof)

def Proof.judgment : Proof → Judgment
  | .node r _ => r.conclusion

def Proof.check : Proof → Bool
  | .node r cs => r.side && Object.Certificates.allFin
    (fun i => (cs i).check && judgmentEqual (cs i).judgment (r.premises.get i))

inductive Accepted : Proof → Judgment → Prop where
  | node (r : Rule) (cs : Fin r.premises.length → Proof) : r.side = true →
      (∀ i, Accepted (cs i) (r.premises.get i)) → Accepted (.node r cs) r.conclusion

def check (p : Proof) (j : Judgment) : Bool := p.check && judgmentEqual p.judgment j

theorem check_exact (p : Proof) (j : Judgment) : check p j = true ↔ Accepted p j := by
  induction p generalizing j with
  | node r cs ih =>
    constructor
    · simp only [check, Proof.check, Bool.and_eq_true, Object.Certificates.allFin_exact,
        Proof.judgment, judgmentEqual_exact]
      rintro ⟨⟨hside,hall⟩,rfl⟩
      refine .node r cs hside (fun i => (ih i _).mp ?_)
      simpa only [check,Bool.and_eq_true,judgmentEqual_exact,Proof.judgment] using hall i
    · intro h
      cases h with
      | node _ _ ok hs =>
        simp only [check,Proof.check,Bool.and_eq_true,Object.Certificates.allFin_exact,
          Proof.judgment,judgmentEqual_exact]
        refine ⟨⟨ok,fun i => ?_⟩,trivial⟩
        simpa only [check,Bool.and_eq_true,judgmentEqual_exact,Proof.judgment] using (ih i _).mpr (hs i)

theorem Accepted.sound {p : Proof} {j : Judgment} (h : Accepted p j) : j.derivable := by
  induction h with
  | node r cs ok hs ih =>
    apply r.sound ok
    intro j hj
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    rw [←hi]
    exact ih i

theorem Rule.assemble (r : Rule) (ok : r.side = true)
    (h : ∀ p ∈ r.premises, ∃ c, Accepted c p) : ∃ c, Accepted c r.conclusion := by
  let f := fun i : Fin r.premises.length => Classical.choose (h (r.premises.get i) (List.get_mem _ _))
  exact ⟨.node r f,.node r f ok (fun i => Classical.choose_spec (h (r.premises.get i) (List.get_mem _ _)))⟩

theorem matrixAssemble {Γ : List Formula} {Δ : List Fm} {p : Fm}
    (d : Object.Derives plain Δ p)
    (h : ∀ q ∈ Δ, ∃ c, Accepted c ⟨Γ,.matrix q⟩) :
    ∃ c, Accepted c ⟨Γ,.matrix p⟩ := by
  obtain ⟨m,hm⟩ := Object.Certificates.complete d
  apply Rule.assemble (.matrix Γ Δ p m) ((Object.Certificates.check_exact _ _).mpr hm)
  intro j hj
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
  exact h q hq

theorem complete {Γ : List Formula} {p : Formula} (d : Derives Γ p) :
    ∃ c, Accepted c ⟨Γ,p⟩ := by
  induction d with
  | @hyp Γ p h => exact Rule.assemble (.hyp Γ p) (decide_eq_true h) (by simp [Rule.premises])
  | matrix d => exact matrixAssemble d (by simp)
  | matrixCut d a ih => exact matrixAssemble d (by intro q h; simp at h; subst q; exact ih)
  | matrixRule d a ih => exact matrixAssemble d ih
  | @impI Γ p q d ih =>
    apply Rule.assemble (.impI Γ p q) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @impE Γ p q d a ih ia =>
    apply Rule.assemble (.impE Γ p q) rfl
    intro j hj; simp [Rule.premises] at hj; rcases hj with rfl|rfl <;> assumption
  | @allI Γ p d ih =>
    apply Rule.assemble (.allI Γ p) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @allE Γ p d t ih =>
    apply Rule.assemble (.allE Γ p t) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @exI Γ p t d ih =>
    apply Rule.assemble (.exI Γ p t) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @exE Γ p q d k ih ik =>
    apply Rule.assemble (.exE Γ p q) rfl
    intro j hj; simp [Rule.premises] at hj; rcases hj with rfl|rfl <;> assumption
  | @classical Γ p d ih =>
    apply Rule.assemble (.classical Γ p) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @botE Γ p d ih =>
    apply Rule.assemble (.botE Γ p) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih

theorem checked_iff (j : Judgment) : (∃ c, check c j = true) ↔ j.derivable :=
  ⟨fun ⟨c,h⟩ => Accepted.sound ((check_exact c j).mp h),
   fun d => let ⟨c,h⟩ := complete d; ⟨c,(check_exact c j).mpr h⟩⟩

/-- Actual checked proof data, using compact token programs for arbitrarily
shared quantifier-free matrix leaves. This composition never expands
those leaf proof DAGs into trees or invokes semantic completeness. -/
structure Checked (j : Judgment) where
  proof : Proof
  accepted : check proof j = true

theorem Checked.derives {j : Judgment} (c : Checked j) : j.derivable :=
  ((check_exact c.proof j).mp c.accepted).sound

def Checked.build (r : Rule) (side : r.side = true)
    (cs : (i : Fin r.premises.length) → Checked (r.premises.get i)) :
    Checked r.conclusion :=
  ⟨.node r (fun i => (cs i).proof),
    (check_exact _ _).mpr (.node r _ side (fun i => (check_exact _ _).mp (cs i).accepted))⟩

/-- Embed an existing portable matrix certificate directly. Its exact
target is checked independently; no expanded matrix proof is constructed. -/
def Checked.fromTokens (Γ : List Formula) (p : Fm) (ts : List Nat)
    (h : Object.Certificates.Compact.tokenCheckFor ts ⟨[],p⟩ = true) :
    Checked ⟨Γ,.matrix p⟩ :=
  build (.packedMatrix Γ [] p ts) h (fun i => i.elim0)

def Checked.allI {Γ : List Formula} {p : Formula}
    (d : Checked ⟨shifted Γ,p⟩) : Checked ⟨Γ,.all p⟩ :=
  build (.allI Γ p) rfl (fun i => Fin.cases d (fun j=>j.elim0) i)

def Checked.allE {Γ : List Formula} {p : Formula} (d : Checked ⟨Γ,.all p⟩) (t : Tm) :
    Checked ⟨Γ,p.plug t⟩ :=
  build (.allE Γ p t) rfl (fun i => Fin.cases d (fun j=>j.elim0) i)

def Checked.exI {Γ : List Formula} {p : Formula} (t : Tm)
    (d : Checked ⟨Γ,p.plug t⟩) : Checked ⟨Γ,.ex p⟩ :=
  build (.exI Γ p t) rfl (fun i => Fin.cases d (fun j=>j.elim0) i)

#print axioms Checked.derives
#print axioms Checked.fromTokens
#print axioms Checked.allI
#print axioms Checked.exI
#print axioms Rule.sound
#print axioms check_exact
#print axioms checked_iff
end Aperture.PRA.Quantified.Certificates
