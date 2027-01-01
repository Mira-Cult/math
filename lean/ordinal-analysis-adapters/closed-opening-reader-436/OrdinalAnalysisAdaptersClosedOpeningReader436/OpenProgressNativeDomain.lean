import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeDomainBase
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.Graded.Port.Numerical
open Aperture.Graded.Port.Numerical.GeneralUpper
open L2Logic.ACA0.DefinableSets
open L2Logic.Arithmetized L2Logic.Arithmetized.Cone
open L2Logic.Pi11CA0.Tests (Layer)
open L2Logic.ACA0.Context
open Aperture.Graded.ArrowFloor.Candidate (modelHolds)
open Aperture.PRA.Packed.Rows
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d n) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressNativeDomain : Ops M := modelOps parity s
local instance instModelOpenProgressNativeDomain : Model M := modelPRA parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s
local notation "D" => s.Definable ES HE
local notation "SetD" => DSet A P Q

variable (L : LayerDomain n d parity s)
theorem actualTestRead (i : Nat) (hi : i<n) (j : Fin (layerTests n d i).length) (a : NEnv M)
    (Y : SetD) : s.evalWith ES HE i Y.val (layerTests n d i)[j] (Skolem.initialEnv parity s (a 1)) ↔
      holds A ((Layers.bank n d i (Layers.level n d 1 i)).ps[j.val]'(by rw [←testsLength n d i];exact j.isLt))
        a (upd (tableAssignment n d parity s L) (Layers.level n d 1 i).I.succ Y) := by
  let l := Layers.bank n d i (Layers.level n d 1 i)
  let st := Layers.level n d 1 i
  have hj : j.val<(Layers.bodies d i).length := by simpa [layerTests] using j.isLt
  let body := (Layers.bodies d i)[j.val]'hj
  let r := Logical.opening st.T (Layers.value n d st (fun _=>st.I+1) body)
  have hI : l.I=st.I := rfl
  have hU : l.U=st.I+1 := rfl
  have hJ : j.val<l.ps.length := by simpa [l,Layers.bank] using hj
  have htest : (layerTests n d i)[j]=relationCode
      (fun X=>if X=st.I then table n d i else .row i (.var 0) true) r := by
    change ((Layers.bodies d i).map (fun a=>relationCode
      (fun X=>if X=st.I then table n d i else .row i (.var 0) true)
      (Logical.opening st.T (Layers.value n d st (fun _=>st.I+1) a))))[j.val] = _
    rw [List.getElem_map]
  have hps : l.ps[j.val]=r.compile (fun _=>.var 1) := by
    unfold l
    simp only [Layers.bank,List.getElem_map,Layers.test]
    rfl
  rw [htest]
  change _ ↔ holds A l.ps[j.val] a (upd (tableAssignment n d parity s L) (st.I+1) Y)
  rw [hps]
  rw [relationCodeReadWith parity s _ (fun X k hk=>?_)]
  · rw [nativeCompileRead A (actualModelGraphRead n d parity s) rfl]
    have he : (fun j : Fin 1=>Skolem.initialEnv parity s (a 1) j.val)=fun _=>a 1 :=
      funext (fun j=>Fin.cases rfl (fun j=>Fin.elim0 j) j)
    rw [he]
    apply modelHoldsSetCongr n d parity s
    intro X hX v
    have hs : X=l.I ∨ X=l.U := l.scopedSets l.ps[j.val] (List.getElem_mem _) X
      (by rw [hps,Relation.compileSetNames];exact hX)
    rcases hs with h|h
    · subst X
      rw [hI]
      unfold setInterpret
      simp only [ite_true]
      rw [s.evalWithLower ES HE i Y.val _ _ (tableLower n d i)]
      have huv : upd (tableAssignment n d parity s L) (st.I+1) Y st.I =
          tableAssignment n d parity s L st.I := by simp [upd]
      rw [huv]
      change evalUnary parity s (table n d i) v ↔
        (tableAssignment n d parity s L (Layers.level n d 1 i).I).val v
      rw [tableValue n d parity s L i (Nat.le_of_lt hi)]
      rfl
    · subst X
      rw [hU]
      unfold setInterpret
      simp [Seed.evalWith,s.termValueVar,Seed.bindEnv,upd]
  · split at hk
    · exact tableUnary n d i k hk
    · simpa [Formula.free,NTerm.free] using hk

/-- The literal universal test over the *native* DSet domain is
equivalent to row membership. The reverse direction uses the
particular actual canonical branch witness, not an unrestricted
reverse theorem for arbitrary source-definable sets. -/
theorem nativeLayerRoot (i : Nat) (hi : i<n) (j : Fin (layerTests n d i).length) (a : NEnv M) :
    row n d n parity s i (at1 (Skolem.rootPR (1+j.val)) (a 1)) ↔
      ∀ Y : SetD,holds A ((Layers.bank n d i (Layers.level n d 1 i)).ps[j.val]'(by rw [←testsLength n d i];exact j.isLt))
        a (upd (tableAssignment n d parity s L) (Layers.level n d 1 i).I.succ Y) := by
  constructor
  · intro h Y
    apply (actualTestRead n d parity s L i hi j a Y).mp
    exact (layerRootIff n d n parity s i hi j (a 1)).mp h Y.val
      (Classical.choice (dsetSource parity s Y.property))
  · intro h
    by_contra hn
    have hout : outside n d n parity s i (branchRoot n d n parity s j.val (a 1)) := hn
    let Y : SetD := ⟨branchOracle n d n parity s i hi j.val (a 1) hout,
      L.branchDef i hi j (a 1) hout⟩
    have hg := (actualTestRead n d parity s L i hi j a Y).mpr (h Y)
    have hb := branchOriginalTruth n d n parity s i hi j (a 1) hout
    have hs := layerTestsScope n d i (layerTests n d i)[j] (List.getElem_mem _)
    have he := evalWithFreeAgree parity s i Y.val ((layerTests n d i)[j]).neg
      (decodedEnv parity s (Skolem.semInit parity s (a 1)).env) (Skolem.initialEnv parity s (a 1)) (fun k hk=>?_ )
    · exact ((evalWithNeg parity s i Y.val _ _).mp (he.mp hb)) hg
    · have hk' : k∈(layerTests n d i)[j].free := by simpa only [Formula.free_neg] using hk
      rw [hs k hk']
      exact slotZ (a 1) Z

theorem oneLayerSetup (i : Nat) (hi : i<n) (a : NEnv M) :
    holds A (Layers.bank n d i (Layers.level n d 1 i)).setup a (tableAssignment n d parity s L) := by
  let st := Layers.level n d 1 i
  let l := Layers.bank n d i st
  apply (layerSetupRead A l a (tableAssignment n d parity s L)).mpr
  intro w
  have hj : l.J=(Layers.level n d 1 (i+1)).I := rfl
  have hI : l.I=st.I := rfl
  have hU : l.U=st.I+1 := rfl
  have hx : l.x=1 := rfl
  rw [hj,tableValue n d parity s L (i+1) (Nat.succ_le_of_lt hi)]
  change evalUnary parity s (nextTable l i (table n d i)) w ↔ _
  rw [nextTableRead parity s l i (table n d i) (tableUnary n d i)]
  constructor
  · rintro ⟨hcopy,hrows⟩ Y
    refine ⟨?_,?_⟩
    · intro v hv
      rw [hI,tableValue n d parity s L i (Nat.le_of_lt hi)]
      exact hcopy v (hv.trans (addressRead n d parity s l 0 v))
    · intro k hk v hv
      let j : Fin (layerTests n d i).length := ⟨k,by rw [testsLength n d i];exact hk⟩
      let ρ := upd (upd a l.z w) l.x v
      have he : ρ 1=v := by simp [ρ,hx,upd]
      have hrow := hrows k hk v (hv.trans (addressRead n d parity s l (k+1) v))
      have hrow' : row n d n parity s i (at1 (Skolem.rootPR (1+j.val)) (ρ 1)) := by
        rw [he,Nat.add_comm];exact hrow
      exact (nativeLayerRoot n d parity s L i hi j ρ).mp hrow' Y
  · intro h
    let Y0 : SetD := (tableAssignment n d parity s L) l.I
    refine ⟨?_,?_⟩
    · intro v hv
      have hh := (h Y0).1 v (hv.trans (addressRead n d parity s l 0 v).symm)
      rw [hI,tableValue n d parity s L i (Nat.le_of_lt hi)] at hh
      exact hh
    · intro k hk v hv
      let j : Fin (layerTests n d i).length:=⟨k,by rw [testsLength n d i];exact hk⟩
      let ρ := upd (upd a l.z w) l.x v
      have he : ρ 1=v := by simp [ρ,hx,upd]
      have hrow := (nativeLayerRoot n d parity s L i hi j ρ).mpr (fun Y=>
        (h Y).2 k hk v (hv.trans (addressRead n d parity s l (k+1) v).symm))
      rw [he,Nat.add_comm] at hrow
      exact hrow

theorem towerLayerMem (k : Nat) (l : Layer) (hl : l∈Layers.tower n d 1 k) :
    ∃ i<k,l=Layers.bank n d i (Layers.level n d 1 i) := by
  induction k with
  | zero=>simp [Layers.tower] at hl
  | succ k ih=>
    rw [Layers.tower] at hl
    rcases List.mem_append.mp hl with hl|hl
    · obtain ⟨i,hi,he⟩:=ih hl
      exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
    · exact ⟨k,Nat.lt_succ_self _,List.mem_singleton.mp hl⟩

theorem allLayerSetup (a : NEnv M) : ∀ q∈tableContext n d,holds A q a (tableAssignment n d parity s L) := by
  unfold tableContext
  intro q hq
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hq
  obtain ⟨i,hi,rfl⟩:=towerLayerMem n d n l hl
  exact oneLayerSetup n d parity s L i hi a

theorem initialTableValue (x : M) :
    ((tableAssignment n d parity s L) 1).val x↔¬thresholdPred parity s (S x) := by
  have he := tableValue n d parity s L 0 (Nat.zero_le _)
  change tableAssignment n d parity s L 1=tableSet n d parity s L 0 _ at he
  rw [he]
  change s.Eval ES HE inputTable (Seed.bindEnv x (fun _=>s.zero ES HE))↔¬thresholdPred parity s (S x)
  unfold inputTable thresholdPred
  rw [s.evalArithNeg]
  simp only [List.map_cons,List.map_nil]
  have e := s.termValueSucc ES HE (Seed.bindEnv x (fun _=>s.zero ES HE)) (.var 0)
  rw [show NTerm.shifted 0 0=(NTerm.var 0).succ from rfl,e,s.termValueVar]
  rw [←graphSuccessor parity s]
  rfl

include L in
theorem nativeMinimumFromDomain (positive : 0<n) :
    (∃ x : M,¬thresholdPred parity s (S x)) →
    ∃ x : M,¬thresholdPred parity s (S x) ∧
      ∀ y : M,¬thresholdPred parity s (S y)→at2 (orderPR n d) y x≠Aperture.PRA.O := by
  let ss := tableAssignment n d parity s L
  let a : NEnv M := fun _=>Z
  have hh := minimumInDefinableModel (modelPAWithPredicates parity s) a ss n d positive
    (allLayerSetup n d parity s L a)
  have hm := (nativeCompileRead A (actualModelGraphRead n d parity s) rfl (good 1 entire (.check (orderPR n d))) Fin.elim0 a ss).mp hh
  change modelHolds (fun X=>(ss X).val) (.imp (occupied 1 entire) (.ex (least 1 entire (.check (orderPR n d))))) _ at hm
  simp only [modelHolds,occupied,Aperture.Graded.ArrowFloor.Candidate.modelEx,least,member,
    Aperture.Graded.ArrowFloor.Candidate.modelAnd,entire,Equations.proj,Fin.cases_zero,imp_self,and_true] at hm
  intro h
  have h0 : ∃ x,(ss 1).val x := by
    obtain ⟨x,hx⟩:=h
    exact ⟨x,(initialTableValue n d parity s L x).mpr hx⟩
  obtain ⟨x,hx,hmin⟩:=hm h0
  refine ⟨x,(initialTableValue n d parity s L x).mp hx,?_⟩
  intro y hy
  have h := hmin y
  simp [Relation.and,Relation.project,modelHolds,projectPR,composeInputs,Equations.comp,Equations.proj,other,firstTwo] at h
  exact h ((initialTableValue n d parity s L y).mpr hy)

#print axioms nativeMinimumFromDomain

end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
