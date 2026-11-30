import BuchholzBeeper.Machine59.BootstrapRenew
import BuchholzBeeper.Machine59.OmegaZero
import BuchholzBeeper.Machine59.PositiveCompare
import BuchholzBeeper.Machine59.PositiveCopy

/-!
# End-to-End Physical TM Simulation (`m60_simulates_buchholz_hydra`, `m59_simulates_buchholz_hydra`)

Combines all four role-level phase proofs (`BootstrapRenew`, `OmegaZero`, `PositiveCompare`,
`PositiveCopy`) into `machine59RoleSim : RoleSimulatesBuchholzHydra`, and lifts simultaneously
via `Capsules.lean` to:
- `m60_simulates_buchholz_hydra : SimulatesBuchholzHydra M60 3 false`
- `m59_simulates_buchholz_hydra : SimulatesBuchholzHydra M59 3 false`
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

private theorem fusedZero_absurd_of_posLeaf {rc : RConfig} {a : OT} {u p : Nat} {o : Int}
    (hfused : FusedZeroCheckpoint rc a p o)
    (hdom : otDom a = .fan2)
    (hlbl : rightmostLeafOT a = some (.fin (u + 1))) : False := by
  rcases hfused with ⟨outerPrefZ, vZ, b0Z, ⟨_, _, _, _, hcpZ, _⟩, _, _, _⟩
  obtain ⟨_, outerPrefP, vP, itemsP, _, _, hcpP, _⟩ := hydra_pos_decomp hdom hlbl
  have hnum : numPairs (.fin (u + 1)) = List.replicate (2 * u + 1) .pN ++ [.pN, .pN, .pN] := by
    have hlen : 2 * (u + 1 + 1) = (2 * u + 1) + 3 := by omega
    rw [numPairs, hlen, ← replicate_add_eq]; rfl
  have hrevZ : (contourPairs a).reverse.take 3 = [.pN, .pN, .pU] := by
    rw [hcpZ, List.reverse_append]
    rfl
  have hrevP : (contourPairs a).reverse.take 3 = [.pN, .pN, .pN] := by
    have hcpP' : contourPairs a =
        (outerPrefP ++ ([.pU] ++ numPairs (.fin vP)) ++ rejItemsPairs itemsP ++ [.pU] ++
          List.replicate (2 * u + 1) .pN) ++ [.pN, .pN, .pN] := by
      simpa [hnum, List.append_assoc] using hcpP
    rw [hcpP', List.reverse_append]
    rfl
  rw [hrevZ] at hrevP
  nomatch hrevP

/-- Complete role-level simulation of the modified Buchholz Hydra by the 94-role machine. -/
def machine59RoleSim : RoleSimulatesBuchholzHydra where
  AtRole := AtCheckpoint
  hRoleSafe := atCheckpoint_safe
  hBoot := boot_phase
  hRenew := renew_phase
  hWork := by
    intro rc a a' p p' isOm ⟨hp, o, hstate⟩ hin hstep
    obtain ⟨_, hcls⟩ := hydra_step_classify hstep
    rcases hcls with ⟨hom, hdom, ha', hp', _⟩ | ⟨h0, ha', hp', _⟩ | ⟨u, hlbl, hdom, ha', hp', _⟩
    · -- Case 1: `Ω`-leaf (`rightmostLeafOT a = some .omega`)
      subst ha' hp'
      rcases hstate with hnorm | ⟨_, _, _, ⟨_, hdomF, _⟩, _⟩
      · exact omega_phase hp hnorm hin hom
      · rw [hdom] at hdomF; nomatch hdomF
    · -- Case 2: `0`-leaf (`rightmostLeafOT a = some (.fin 0)`)
      subst ha' hp'
      rcases hstate with hnorm | hfused
      · exact zero_from_normal_phase hp hnorm h0
      · exact zero_from_fused_phase hp hfused
    · -- Case 3: positive finite leaf (`rightmostLeafOT a = some (.fin (u + 1))`, `otDom a = .fan2`)
      subst ha' hp'
      rcases hstate with hnorm | hfused
      · obtain ⟨n1, rcMid, v, outerPref, items, hn1, hs1, _, houterNU, hhandoff, hbranch⟩ :=
          positive_compare_phase hp hnorm hdom hlbl
        have hscNe : stepConstOT a ≠ [] := (hydra_pos_decomp hdom hlbl).1
        rcases hbranch with ⟨rfl, hiz⟩ | ⟨hneItems, k, hout⟩
        · obtain ⟨n2, rc', hn2, hs2, hat'⟩ :=
            positive_copy_bare_phase hp (by simpa [rejItemsPairs] using hhandoff) hiz
          exact ⟨n1 + n2, rc', by omega, hs1.trans hs2, hat'⟩
        · cases items with
          | nil => exact absurd rfl hneItems
          | cons item rest =>
            obtain ⟨dpRest, hdpCons, hdpRestNU⟩ := rejItemsPairs_cons_pU item rest
            rw [hdpCons] at hhandoff hout
            obtain ⟨n2, rc', hn2, hs2, hat'⟩ :=
              positive_copy_nonbare_phase hp hscNe houterNU hdpRestNU hhandoff hout
            exact ⟨n1 + n2, rc', by omega, hs1.trans hs2, hat'⟩
      · exact absurd (fusedZero_absurd_of_posLeaf hfused hdom hlbl) id

/-- `M60` (`paired-context60.tm`) faithfully simulates the modified Buchholz Hydra. -/
noncomputable def m60_simulates_buchholz_hydra : SimulatesBuchholzHydra M60 3 false :=
  machine59RoleSim.toM60

/-- `M59` (`paired-detour59.tm`) faithfully simulates the modified Buchholz Hydra. -/
noncomputable def m59_simulates_buchholz_hydra : SimulatesBuchholzHydra M59 3 false :=
  machine59RoleSim.toM59

end BuchholzBeeper.Machine59
