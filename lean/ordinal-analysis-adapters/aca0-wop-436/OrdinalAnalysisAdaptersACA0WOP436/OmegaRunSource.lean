import OrdinalAnalysisAdaptersACA0WOP436.OmegaPrefixRules
import OrdinalAnalysisAdaptersACA0WOP436.OmegaRunModel
import PRAL2Bridge.PRProjectedContradiction
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassCode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open ParameterFreeReaders.PackedWords
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model L2Logic.OmegaExponent.WordModel
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem entryModel {M:Type}[Ops M][Model M](i w:M):at2 entryPR i w=slot i w:=by
  unfold at2 entryPR elem slot
  rw [headE,twoE,Equations.proj,Equations.proj,iterE]
  rfl

theorem projectedLength {m:Nat}{M:Type}[Ops M][Model M](w out:Fin m)(xs:Fin m→M):
    (projectedValueCheck lengthPR (fun _=>w) out).value xs=O↔lengthM (xs w)=xs out := by
  rw [projectedValueCheckIff]
  have e:(fun _ : Fin 1=>xs w)=Aperture.PRA.push (xs w) Fin.elim0:=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e]
  rfl

theorem projectedEntry {m:Nat}{M:Type}[Ops M][Model M](i w out:Fin m)(xs:Fin m→M):
    (projectedValueCheck entryPR (v2 i w) out).value xs=O↔slot (xs i) (xs w)=xs out:=by
  rw [projectedValueCheckIff,mapV2]
  change at2 entryPR (xs i) (xs w)=xs out ↔ _
  rw [entryModel]

theorem projectedRunEnd {m:Nat}{M:Type}[Ops M][Model M](w k e out:Fin m)(xs:Fin m→M):
    (projectedValueCheck runEndProgram (v3 w k e) out).value xs=O↔runEnd (xs w) (xs k) (xs e)=xs out:=by
  rw [projectedValueCheckIff,mapV3]
  change at3 runEndProgram (xs w) (xs k) (xs e)=xs out ↔ _
  rw [runEndModel]

def ltProjected {m:Nat}(i j:Fin m):ProjectedCheck m :=
  projected (ltFlag (.proj 0) (.proj 1)) (v2 i j)

def leProjected {m:Nat}(i j:Fin m):ProjectedCheck m :=
  projected leProgram (v2 i j)

def eqProjected {m:Nat}(i j:Fin m):ProjectedCheck m :=
  projected (eqFlag (.proj 0) (.proj 1)) (v2 i j)

theorem ltProjectedIff {m:Nat}{M:Type}[Ops M][Model M](i j:Fin m)(xs:Fin m→M):
    (ltProjected i j).value xs=O↔xs i<ₚxs j:=by
  unfold ltProjected ProjectedCheck.value projected
  rw [mapV2,ltFlagIff,Equations.proj,Equations.proj]
  rfl

theorem leProjectedIff {m:Nat}{M:Type}[Ops M][Model M](i j:Fin m)(xs:Fin m→M):
    (leProjected i j).value xs=O↔xs i≤ₚxs j:=by
  unfold leProjected ProjectedCheck.value projected
  rw [mapV2]
  exact leProgramIff _ _

theorem eqProjectedIff {m:Nat}{M:Type}[Ops M][Model M](i j:Fin m)(xs:Fin m→M):
    (eqProjected i j).value xs=O↔xs i=xs j:=by
  unfold eqProjected ProjectedCheck.value projected
  rw [mapV2,eqFlagIff,Equations.proj,Equations.proj]
  rfl

theorem ltProjectedRead {m:Nat}(i j:Fin m)(ts:Fin m→Term):
    D T Γ ((ltProjected i j).formula ts)↔D T Γ (.lt (ts i) (ts j)):=by
  unfold ltProjected ProjectedCheck.formula projected
  rw [mapV2]
  exact ltFlagRead (.proj 0) (.proj 1) (v2 (ts i) (ts j)) _ _ (eqRefl _) (eqRefl _)

theorem eqProjectedRead {m:Nat}(i j:Fin m)(ts:Fin m→Term):
    D T Γ ((eqProjected i j).formula ts)↔D T Γ (.eq (ts i) (ts j)):=by
  unfold eqProjected ProjectedCheck.formula projected
  rw [mapV2]
  exact eqFlagRead (.proj 0) (.proj 1) (v2 (ts i) (ts j)) _ _ (eqRefl _) (eqRefl _)

theorem leFlagRead (a b:Term):
    D T Γ (graph leProgram (v2 a b) (.num 1))↔D T Γ (.neg (.lt b a)) := by
  let ts:=v2 a b
  let p:PR 2:=ltFlag (.proj 1) (.proj 0)
  constructor
  · intro d
    have bad : D T Γ (.imp (.lt b a) (.eq (.succ .zero) .zero)) := by
      apply introImp
      let Δ:=Γ++[L2.Form.lt b a]
      have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have h:D T Δ (L2.Form.lt b a):=hyp (by simp [Δ])
      let fs:List (ProjectedCheck 2):=[leProjected 0 1,ltProjected 1 0]
      apply projectedRosterFalse fs ?_ ts ?_ (L2.Form.eq (.succ .zero) .zero)
      · intro M _ _ xs h
        have le:=(leProjectedIff 0 1 xs).mp (h _ (by simp [fs]))
        have lt:=(ltProjectedIff 1 0 xs).mp (h _ (by simp [fs]))
        exact notLT _ (leTrans lt le)
      · intro q hq
        simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact weaken d ex
        · exact (ltProjectedRead 1 0 ts).mpr h
    exact mp ((under T Γ).contrapos bad) (lift (.ax (.pa1 .zero)))
  · intro no
    have one:D T Γ (graph (constant 1) ts (.num 1)):=
      graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
    apply graphFiniteCaseSplit (constant 1)
      [eqFlag (.proj 0) (.proj 1),ltFlag (.proj 0) (.proj 1),p]
      (fun _ _ _ xs _=>compareFlags (.proj 0) (.proj 1) xs) ts one
    intro q hq
    simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · apply graphFromModelPredicateImp (eqFlag (.proj 0) (.proj 1)) leProgram ?_ ts (hyp (by simp))
      intro M _ _ xs h
      have e:xs 0=xs 1:=by simpa only [Equations.proj] using (eqFlagIff (.proj 0) (.proj 1) xs).mp h
      have eq:xs=v2 (xs 0) (xs 1):=by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
      rw [eq]
      exact (leProgramIff _ _).mpr (by rw [e];exact leR _)
    · apply graphFromModelPredicateImp (ltFlag (.proj 0) (.proj 1)) leProgram ?_ ts (hyp (by simp))
      intro M _ _ xs h
      have lt:xs 0<ₚxs 1:=by simpa only [Equations.proj] using (ltFlagIff (.proj 0) (.proj 1) xs).mp h
      have eq:xs=v2 (xs 0) (xs 1):=by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
      rw [eq]
      exact (leProgramIff _ _).mpr (leTrans (leStep _) lt)
    · let Δ:=Γ++[graph p ts (.num 1)]
      have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have h:D T Δ (graph p ts (.num 1)):=hyp (by simp [Δ])
      have lt:=(ltFlagRead (.proj 1) (.proj 0) ts b a (eqRefl _) (eqRefl _)).mp h
      exact mp (mp ((under T Δ).ex_falso _ _) (weaken no ext)) lt

theorem runPositiveSource (w k e n j:Term)
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (headw:D T Γ (graph entryPR (v2 k w) e))
    (runw:D T Γ (graph runEndProgram (v3 w k e) j))
    (live:D T Γ (.lt k n)):D T Γ (.lt k j) := by
  let ts:=v5 w k e n j
  let A:=projectedValueCheck (n:=5) lengthPR (fun _=>0) 3
  let B:=projectedValueCheck (n:=5) entryPR (v2 1 0) 2
  let C:=projectedValueCheck (n:=5) runEndProgram (v3 0 1 2) 4
  let L:=ltProjected (m:=5) 1 3
  let G:=ltProjected (m:=5) 1 4
  have a:D T Γ (A.formula ts):=(projectedValueCheckRead lengthPR _ _ ts).mpr lenw
  have b:D T Γ (B.formula ts):=(projectedValueCheckRead entryPR _ _ ts).mpr headw
  have c:D T Γ (C.formula ts):=(projectedValueCheckRead runEndProgram _ _ ts).mpr runw
  have l:D T Γ (L.formula ts):=(ltProjectedRead 1 3 ts).mpr live
  apply (ltProjectedRead 1 4 ts).mp
  apply projectedRoster [A,B,C,L] G ?_ ts ?_
  · intro M _ _ xs hs
    have hA:=(projectedLength 0 3 xs).mp (hs A (by simp))
    have hB:=(projectedEntry 1 0 2 xs).mp (hs B (by simp))
    have hC:=(projectedRunEnd 0 1 2 4 xs).mp (hs C (by simp))
    have hL:=(ltProjectedIff 1 3 xs).mp (hs L (by simp))
    rw [←hA] at hL
    apply (ltProjectedIff 1 4 xs).mpr
    rw [←hC]
    exact runEndPositive _ _ _ hL hB
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact l

theorem runBoundSource (w k e n j:Term)
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (runw:D T Γ (graph runEndProgram (v3 w k e) j))
    (live:D T Γ (.lt k n)):D T Γ (.neg (.lt n j)) := by
  let ts:=v5 w k e n j
  let A:=projectedValueCheck (n:=5) lengthPR (fun _=>0) 3
  let C:=projectedValueCheck (n:=5) runEndProgram (v3 0 1 2) 4
  let L:=ltProjected (m:=5) 1 3
  let G:=leProjected (m:=5) 4 3
  have a:D T Γ (A.formula ts):=(projectedValueCheckRead lengthPR _ _ ts).mpr lenw
  have c:D T Γ (C.formula ts):=(projectedValueCheckRead runEndProgram _ _ ts).mpr runw
  have l:D T Γ (L.formula ts):=(ltProjectedRead 1 3 ts).mpr live
  have result:D T Γ (G.formula ts):=by
    apply projectedRoster [A,C,L] G ?_ ts ?_
    · intro M _ _ xs hs
      have hA:=(projectedLength 0 3 xs).mp (hs A (by simp))
      have hC:=(projectedRunEnd 0 1 2 4 xs).mp (hs C (by simp))
      have hL:=(ltProjectedIff 1 3 xs).mp (hs L (by simp))
      rw [←hA] at hL
      apply (leProjectedIff 4 3 xs).mpr
      rw [←hC,←hA]
      exact runEndBound _ _ _ hL
    · intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl
      · exact a
      · exact c
      · exact l
  exact (leFlagRead j n).mp result

def v7 {A:Type}(a b c d e f g:A):Fin 7→A:=Aperture.PRA.push a (v6 b c d e f g)

theorem runPrefixSource (w k e n j i a:Term)
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (runw:D T Γ (graph runEndProgram (v3 w k e) j))
    (entry:D T Γ (graph entryPR (v2 i w) a))
    (lo:D T Γ (.neg (.lt i k)))(hi:D T Γ (.lt i j)):
    (D T Γ (.lt i n)) ∧ (D T Γ (.eq a e)) := by
  let ts:=v7 w k e n j i a
  let A:=projectedValueCheck (n:=7) lengthPR (fun _=>0) 3
  let B:=projectedValueCheck (n:=7) entryPR (v2 5 0) 6
  let C:=projectedValueCheck (n:=7) runEndProgram (v3 0 1 2) 4
  let L:=leProjected (m:=7) 1 5
  let U:=ltProjected (m:=7) 5 4
  have ha:D T Γ (A.formula ts):=(projectedValueCheckRead lengthPR _ _ ts).mpr lenw
  have hb:D T Γ (B.formula ts):=(projectedValueCheckRead entryPR _ _ ts).mpr entry
  have hc:D T Γ (C.formula ts):=(projectedValueCheckRead runEndProgram _ _ ts).mpr runw
  have hl:D T Γ (L.formula ts):=(leFlagRead k i).mpr lo
  have hu:D T Γ (U.formula ts):=(ltProjectedRead 5 4 ts).mpr hi
  have hs:∀ f∈[A,B,C,L,U],D T Γ (f.formula ts):=by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hl
    · exact hu
  have law (M:Type)[Ops M][Model M](xs:Fin 7→M)
      (hs':∀ f∈[A,B,C,L,U],f.value xs=O): xs 5<ₚxs 3∧xs 6=xs 2 := by
    have hA:=(projectedLength 0 3 xs).mp (hs' A (by simp))
    have hB:=(projectedEntry 5 0 6 xs).mp (hs' B (by simp))
    have hC:=(projectedRunEnd 0 1 2 4 xs).mp (hs' C (by simp))
    have hL:=(leProjectedIff 1 5 xs).mp (hs' L (by simp))
    have hU:=(ltProjectedIff 5 4 xs).mp (hs' U (by simp))
    rw [←hC] at hU
    have out:=runEndPrefix (xs 0) (xs 1) (xs 2) (xs 5) hL hU
    exact ⟨hA ▸ out.1,hB ▸ out.2⟩
  refine ⟨(ltProjectedRead 5 3 ts).mp (projectedRoster [A,B,C,L,U] (ltProjected 5 3) ?_ ts hs),
    (eqProjectedRead 6 2 ts).mp (projectedRoster [A,B,C,L,U] (eqProjected 6 2) ?_ ts hs)⟩
  · intro M _ _ xs h
    exact (ltProjectedIff 5 3 xs).mpr (law M xs h).1
  · intro M _ _ xs h
    exact (eqProjectedIff 6 2 xs).mpr (law M xs h).2

theorem runNextSource (w k e n j a:Term)
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (runw:D T Γ (graph runEndProgram (v3 w k e) j))
    (entry:D T Γ (graph entryPR (v2 j w) a))
    (live:D T Γ (.lt j n)):D T Γ (.neg (.eq a e)) := by
  let ts:=v6 w k e n j a
  let A:=projectedValueCheck (n:=6) lengthPR (fun _=>0) 3
  let B:=projectedValueCheck (n:=6) entryPR (v2 4 0) 5
  let C:=projectedValueCheck (n:=6) runEndProgram (v3 0 1 2) 4
  let L:=ltProjected (m:=6) 4 3
  let E:=eqProjected (m:=6) 5 2
  have ha:D T Γ (A.formula ts):=(projectedValueCheckRead lengthPR _ _ ts).mpr lenw
  have hb:D T Γ (B.formula ts):=(projectedValueCheckRead entryPR _ _ ts).mpr entry
  have hc:D T Γ (C.formula ts):=(projectedValueCheckRead runEndProgram _ _ ts).mpr runw
  have hl:D T Γ (L.formula ts):=(ltProjectedRead 4 3 ts).mpr live
  have bad:D T Γ (.imp (.eq a e) (.eq (.succ .zero) .zero)):=by
    apply introImp
    let Δ:=Γ++[L2.Form.eq a e]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have he:D T Δ (E.formula ts):=(eqProjectedRead 5 2 ts).mpr (by change D T Δ (.eq a e);exact hyp (by simp [Δ]))
    apply projectedRosterFalse [A,B,C,L,E] ?_ ts ?_
    · intro M _ _ xs hs
      have hA:=(projectedLength 0 3 xs).mp (hs A (by simp))
      have hB:=(projectedEntry 4 0 5 xs).mp (hs B (by simp))
      have hC:=(projectedRunEnd 0 1 2 4 xs).mp (hs C (by simp))
      have hL:=(ltProjectedIff 4 3 xs).mp (hs L (by simp))
      have hE:=(eqProjectedIff 5 2 xs).mp (hs E (by simp))
      rw [←hC,←hA] at hL
      apply runEndNext (xs 0) (xs 1) (xs 2) hL
      rw [hC,hB,hE]
    · intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl
      · exact weaken ha ex
      · exact weaken hb ex
      · exact weaken hc ex
      · exact weaken hl ex
      · exact he
  exact mp ((under T Γ).contrapos bad) (lift (.ax (.pa1 .zero)))

#print axioms leFlagRead
#print axioms runPositiveSource
#print axioms runBoundSource
#print axioms runPrefixSource
#print axioms runNextSource
end L2Logic.OmegaExponent
