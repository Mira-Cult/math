import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDue
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBranchSequence
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemMatrix
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemTuple
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPrenex

/-! Exact backward direction of the finite tagged Skolem forest.
Outside membership produces a definable counterexample set for
the original listed formula. The definition and proof hold for
nonstandard model words and indices. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBranchTruth : Ops M := modelOps parity s
local instance instModelOpenProgressBranchTruth : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s

def branchChoice (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) (a : M) : M :=
  Classical.choose (branchAssignmentTotal n d m parity s i hi j z hroot a)

theorem branchChoiceRead (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) (a : M) :
    branchAssignment n d m parity s i j z a (branchChoice n d m parity s i hi j z hroot a) :=
  Classical.choose_spec (branchAssignmentTotal n d m parity s i hi j z hroot a)

/-- The counterexample set itself is definable by the canonical
assignment graph. Its value at an arbitrary internal number a
is read at the literal pair(0,a) address. -/
def branchOracle (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) (a : M) : Prop :=
  branchChoice n d m parity s i hi j z hroot (pairN Z a)=Aperture.PRA.O

def branchOracleDef (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) :
    D (fun xs : Fin 1→M=>branchOracle n d m parity s i hi j z hroot (xs 0)) := by
  let a : E 1 := ModelExpr.arg 0
  let b := ModelExpr.two (Aperture.Code.pair (.proj 0 : PR 2) (.proj 1)) (ModelExpr.param Z) a
  let o : E 1 := ModelExpr.param Aperture.PRA.O
  -- pair is a compound PR expression, so use the actual pairing program directly.
  have hb : b.value=(fun xs=>pairN Z (xs 0)) := by
    funext xs
    change eval (Aperture.Code.pair (.proj 0 : PR 2) (.proj 1)) (push Z (push (xs 0 : M) Fin.elim0)) = _
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  apply (b.binary o (branchAssignmentDef n d m parity s i j z)).congr
  intro xs
  change branchAssignment n d m parity s i j z (b.value xs) Aperture.PRA.O ↔ _
  rw [hb]
  unfold branchOracle
  constructor
  · intro h
    exact branchAssignmentUnique n d m parity s (branchChoiceRead n d m parity s i hi j z hroot _) h
  · intro h
    rw [←h]
    exact branchChoiceRead n d m parity s i hi j z hroot _

theorem branchMatrixTruth (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j.val z)) (U : Nat→M) :
    let p := Prenex.convert ((layerTests n d i)[j]).neg
    let F := branchChoice n d m parity s i hi j.val z hroot
    s.evalWith ES HE i (branchOracle n d m parity s i hi j.val z hroot) p.matrix
      (decodedEnv parity s (Skolem.semRun parity s F U p.quantifiers (Skolem.semInit parity s z)).env) := by
  intro p F
  let st := Skolem.semRun parity s F U p.quantifiers (Skolem.semInit parity s z)
  let u := Skolem.packUniversal parity s U (Skolem.universalCount p.quantifiers)
  let addr := Skolem.oracleAddresses parity s i p.matrix st.env
  obtain ⟨b,hb⟩ := Skolem.finiteStrictBound parity s (u::st.addresses++addr)
  obtain ⟨x,hx⟩ := branchEndpointTotal n d m parity s i hi j.val z hroot b
  let g : M := nodeWordM n d m parity s x
  have hw : width g=b := (branchEndpointInvariant n d m parity s i j z b x hx).2.2
  have hslot (a : M) (ha : a<ₚ width g) : slot a g=F a := by
    rw [hw] at ha
    exact branchAssignmentPrefix n d m parity s i j z a b (F a) x
      (branchChoiceRead n d m parity s i hi j.val z hroot a) hx ha
  have hU (a : Nat) (ha : a<Skolem.universalCount p.quantifiers) : slot (lit a) u=U a :=
    Skolem.packSlot parity s U a _ ha
  have hu : width u=lit (Skolem.universalCount p.quantifiers) := Skolem.packWidth parity s U _
  have hdu : u<ₚ width g := by rw [hw];exact hb u (List.mem_cons_self)
  have hda : ∀ a∈st.addresses,a<ₚ width g := by
    intro a ha
    rw [hw]
    exact hb a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
  have hdo : ∀ a∈addr,a<ₚ width g := by
    intro a ha
    rw [hw]
    exact hb a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))
  have hvalid := branchEndpointValid n d m parity s i hi j z b x hroot hx
  have hmat := Skolem.dueMatrix parity s i p F U g u z hvalid hslot hU hu hdu hda hdo
  apply (Skolem.matrixOracleAgree parity s i p.matrix (Prenex.convertQF _)
    (Skolem.bitsAt parity s g) (branchOracle n d m parity s i hi j.val z hroot)
    (decodedEnv parity s st.env) ?_).mp hmat
  intro t ht
  let a : M := s.termValue ES HE t (decodedEnv parity s st.env)
  have haddr : pairN Z a<ₚ width g := hdo _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  change Skolem.bitsAt parity s g a ↔ F (pairN Z a)=Aperture.PRA.O
  unfold Skolem.bitsAt Skolem.oneM
  rw [←modelOne]
  change (Aperture.PRA.O : M)=eval Skolem.bitLookupPR (Skolem.vec2 parity s g a) ↔ _
  simp only [Skolem.bitLookupPR,Skolem.lookupEval,Skolem.bitAddrEval,Equations.proj]
  change (Aperture.PRA.O : M)=slot (pairN Z a) g ↔ _
  rw [hslot _ haddr]
  exact eq_comm

theorem branchPrenexTruth (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j.val z)) :
    s.evalWith ES HE i (branchOracle n d m parity s i hi j.val z hroot)
      (Prenex.convert ((layerTests n d i)[j]).neg).formula
      (decodedEnv parity s (Skolem.semInit parity s z).env) := by
  apply Skolem.prenexFromRuns parity s i _ (branchChoice n d m parity s i hi j.val z hroot)
  intro U
  exact branchMatrixTruth n d m parity s i hi j z hroot U

theorem branchOriginalTruth (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j.val z)) :
    s.evalWith ES HE i (branchOracle n d m parity s i hi j.val z hroot)
      ((layerTests n d i)[j]).neg
      (decodedEnv parity s (Skolem.semInit parity s z).env) := by
  apply (s.evalWithPrenex ES HE i _ _ _).mpr
  exact branchPrenexTruth n d m parity s i hi j z hroot

#print axioms branchOracleDef
#print axioms branchOriginalTruth
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
