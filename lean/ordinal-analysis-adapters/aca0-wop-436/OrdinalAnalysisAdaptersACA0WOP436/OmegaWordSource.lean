import OrdinalAnalysisAdaptersACA0WOP436.OmegaWordModel
import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentFormula
import OrdinalAnalysisAdaptersACA0WOP436.WellOrderMinimum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open ParameterFreeReaders.PackedWords
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows

variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def entryPR : PR 2 := elem (.proj 0) (.proj 1)

theorem lengthValue {m:Nat}(idx:Fin m)(ts:Fin m→Term)(n:Term)
    (h:D T Γ (graph lengthPR (fun _=>ts idx) n)):
    D T Γ (graph (len (.proj idx)) ts n) :=
  graphCompIntro lengthPR (fun _=>.proj idx) ts (fun _=>ts idx) n (fun _=>eqRefl _) h

theorem validEntry (w i n a:Term)
    (ok:D T Γ (validWord.compile (fun _=>w)))
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (ent:D T Γ (graph entryPR (v2 i w) a))
    (live:D T Γ (.lt i n)):
    D T Γ (.mem a 1) := by
  let P:Relation 2:=.imp (ltR (.proj 0) (len (.proj 1))) (inD (elem (.proj 0) (.proj 1)))
  have all:D T Γ ((Relation.all P).compile (fun _=>w)):=mp ((under T Γ).and_left _ _) ok
  have h:=allCompileElim P (fun _=>w) i all
  have e:(Fin.cases i (fun _=>w):Fin 2→Term)=v2 i w:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e] at h
  have l:=lengthValue 1 (v2 i w) n lenw
  have lt := (ltFlagRead (.proj 0) (len (.proj 1)) (v2 i w) i n (eqRefl _) l).mpr live
  exact (memCompileValue entryPR (v2 i w) 1 a ent).mp (mp h lt)

theorem entryProjected {m:Nat}(j w:Fin m)(ts:Fin m→Term)(a:Term)
    (h:D T Γ (graph entryPR (v2 (ts j) (ts w)) a)):
    D T Γ (graph (elem (.proj j) (.proj w)) ts a) := by
  apply (graphFromModelEquality (elem (.proj j) (.proj w)) (projectPR entryPR (v2 j w)) ?_ ts a).mpr
  · exact (projectGraphRead entryPR (v2 j w) ts a).mpr h
  · intro M _ _ xs
    unfold elem entryPR projectPR
    rw [Equations.comp]
    simp only [headE,twoE,Equations.proj]
    have e:(fun i:Fin 2=>xs (v2 j w i))=v2 (xs j) (xs w):=mapV2 xs j w
    rw [e]
    unfold elem; rw [headE,twoE,Equations.proj,Equations.proj]; rfl

theorem lessXRead {m:Nat}(f g:PR m)(ts:Fin m→Term)(a b:Term)
    (df:D T Γ (graph f ts a))(dg:D T Γ (graph g ts b)):
    D T Γ ((lessX f g).compile ts) ↔ D T Γ ((lessX (.proj 0) (.proj 1)).compile (v2 a b)) := by
  have law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin m→M,
      eval (pair f g) xs=eval (.comp pairPR (v2 f g)) xs:=by
    intro M _ _ xs
    rw [pairE,Equations.comp]
    unfold pairPR
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  constructor
  · intro h
    apply withGraphValue pairPR (v2 a b) _ []
    intro z _ p
    let Δ:=Γ++[graph pairPR (v2 a b) (.var z)]
    have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
    have c:D T Δ (graph (.comp pairPR (v2 f g)) ts (.var z)):=
      graphCompIntro pairPR (v2 f g) ts (v2 a b) (.var z)
        (fun i=>Fin.cases (weaken df ext) (fun j=>Fin.cases (weaken dg ext) (fun u=>Fin.elim0 u) j) i) p
    have cp:=(graphFromModelEquality (pair f g) (.comp pairPR (v2 f g)) law ts (.var z)).mpr c
    exact (memCompileValue pairPR (v2 a b) 2 (.var z) p).mpr
      ((memCompileValue (pair f g) ts 2 (.var z) cp).mp (weaken h ext))
  · intro h
    apply withGraphValue pairPR (v2 a b) _ []
    intro z _ p
    let Δ:=Γ++[graph pairPR (v2 a b) (.var z)]
    have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
    have c:D T Δ (graph (.comp pairPR (v2 f g)) ts (.var z)):=
      graphCompIntro pairPR (v2 f g) ts (v2 a b) (.var z)
        (fun i=>Fin.cases (weaken df ext) (fun j=>Fin.cases (weaken dg ext) (fun u=>Fin.elim0 u) j) i) p
    have cp:=(graphFromModelEquality (pair f g) (.comp pairPR (v2 f g)) law ts (.var z)).mpr c
    exact (memCompileValue (pair f g) ts 2 (.var z) cp).mpr
      ((memCompileValue pairPR (v2 a b) 2 (.var z) p).mp (weaken h ext))

def orderedPair (a b:Term):L2.Form := (lessX (.proj 0) (.proj 1)).compile (v2 a b)

theorem weakOrderRead {m:Nat}(f g:PR m)(ts:Fin m→Term)(a b:Term)
    (df:D T Γ (graph f ts a))(dg:D T Γ (graph g ts b)):
    D T Γ ((leX f g).compile ts) ↔ D T Γ (.or (.eq a b) (orderedPair a b)) := by
  constructor
  · intro d
    change D T Γ (.or (graph (eqFlag f g) ts (.num 1)) ((lessX f g).compile ts)) at d
    apply mp ((under T Γ).or_elim ?_ ?_) d
    · apply introImp
      let Δ:=Γ++[graph (eqFlag f g) ts (.num 1)]
      have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
      exact (under T Δ).or_inl ((eqFlagRead f g ts a b (weaken df ext) (weaken dg ext)).mp (hyp (by simp [Δ])))
    · apply introImp
      let Δ:=Γ++[(lessX f g).compile ts]
      have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
      exact (under T Δ).or_inr ((lessXRead f g ts a b (weaken df ext) (weaken dg ext)).mp (hyp (by simp [Δ])))
  · intro d
    change D T Γ (.or (graph (eqFlag f g) ts (.num 1)) ((lessX f g).compile ts))
    apply mp ((under T Γ).or_elim ?_ ?_) d
    · apply introImp
      let Δ:=Γ++[L2.Form.eq a b]
      have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
      exact (under T Δ).or_inl ((eqFlagRead f g ts a b (weaken df ext) (weaken dg ext)).mpr (hyp (by simp [Δ])))
    · apply introImp
      let Δ:=Γ++[orderedPair a b]
      have ext:∀ c∈Γ,c∈Δ:=fun c hc=>List.mem_append_left _ hc
      exact (under T Δ).or_inr ((lessXRead f g ts a b (weaken df ext) (weaken dg ext)).mpr (hyp (by simp [Δ,orderedPair])))

theorem validNonincrease (w i j n a b:Term)
    (ok:D T Γ (validWord.compile (fun _=>w)))
    (lenw:D T Γ (graph lengthPR (fun _=>w) n))
    (ei:D T Γ (graph entryPR (v2 i w) a))
    (ej:D T Γ (graph entryPR (v2 j w) b))
    (ij:D T Γ (.lt i j))(live:D T Γ (.lt j n)):
    D T Γ (.or (.eq b a) (orderedPair b a)) := by
  let P:Relation 3:=.imp (Relation.and (ltR (.proj 1) (.proj 0)) (ltR (.proj 0) (len (.proj 2))))
    (leX (elem (.proj 0) (.proj 2)) (elem (.proj 1) (.proj 2)))
  have all:D T Γ ((Relation.all (.all P)).compile (fun _=>w)):=mp ((under T Γ).and_right _ _) ok
  have h:=allCompileElim (.all P) (fun _=>w) i all
  have e:(Fin.cases i (fun _=>w):Fin 2→Term)=v2 i w:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e] at h
  have h2:=allCompileElim P (v2 i w) j h
  have e2:(Fin.cases j (v2 i w):Fin 3→Term)=v3 j i w:=by
    funext k;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) l) k
  rw [e2] at h2
  have ti := (ltFlagRead (.proj 1) (.proj 0) (v3 j i w) i j (eqRefl _) (eqRefl _)).mpr ij
  have lg:=lengthValue 2 (v3 j i w) n lenw
  have tj := (ltFlagRead (.proj 0) (len (.proj 2)) (v3 j i w) j n (eqRefl _) lg).mpr live
  have weak := mp h2 ((under T Γ).and_intro ti tj)
  exact (weakOrderRead (elem (.proj 0) (.proj 2)) (elem (.proj 1) (.proj 2)) (v3 j i w) b a
    (entryProjected 0 2 (v3 j i w) b ej) (entryProjected 1 2 (v3 j i w) a ei)).mp weak

#print axioms validEntry
#print axioms entryProjected
#print axioms validNonincrease
end L2Logic.OmegaExponent
