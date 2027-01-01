import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRows
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge UniformHenkin PRSource
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

theorem rowLeastDef (i : Nat) (hi : i<m) (P : M→Prop)
    (D : s.Definable ES HE (fun xs : Fin 1→M=>P (xs 0)))
    (closed : ∀ x,(∀ y,childRel n d m parity s i y x→P y)→P x)
    (x : M) (hrow : row n d m parity s i x) : P x := by
  have he (z : M) : s.Eval ES HE D.formula (Seed.bindEnv z D.params)↔P z := by
    have e : Seed.bindEnv z D.params=s.envPrefix ES HE (fun _ : Fin 1=>z) D.params := by
      funext j
      cases j with
      | zero=>rfl
      | succ j=>
        have h := s.envPrefixParam ES HE (fun _ : Fin 1=>z) D.params j
        rw [Nat.add_comm 1 j] at h
        exact h.symm
    rw [e]
    exact D.exact _
  apply (he x).mp
  apply rowLeast n d m parity s i hi D.formula D.params _ x hrow
  intro y hy
  apply (he y).2
  exact closed y (fun z hz=>(he z).1 (hy z hz))

#print axioms rowLeastDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
