import ArithmeticProofPlans.Source

/-! Deterministic right-introduction pass. It uses the already checked rule
packets, not a second inference table. Non-invertible witnesses/choices,
unknown formulas and failed side conditions remain explicit holes. -/
namespace ProofPlans.Source
open Z3Source

def introduction (g : Goal) : Option Action :=
  match g.seq.suc with
  | .all _ _ :: _ => some .allR
  | .imp _ _ :: _ => some .impR
  | .and _ _ :: _ => some .andR
  | .neg _ :: _ => some .negR
  | _ => none

/-- Exhaust only the declared introduction policy to this finite depth.
    No proof is assumed when the policy stops. -/
def introPlan : Nat → (g : Goal) → Plan Checked g
  | 0, g => .hole g
  | n+1, g =>
      match rule g .id with
      | some (.close p) => .close p
      | _ =>
        match introduction g with
        | none => .hole g
        | some r =>
          match rule g r with
          | some (.close p) => .close p
          | some (.unary a emit) => .unary (introPlan n a) emit
          | some (.binary a b emit) => .binary (introPlan n a) (introPlan n b) emit
          | none => .hole g

/-- Same generic soundness theorem; even the automated policy introduces no
    trust boundary. Its residual goals must still be discharged. -/
theorem introSound (n : Nat) (g : Goal)
    (s : Evidence Checked (introPlan n g).obligations) :
    infer g.ctx (Plan.assemble Checked (introPlan n g) s).val = some g.seq :=
  assembled _ s

#print axioms introSound
end ProofPlans.Source
