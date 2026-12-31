import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassLocalSource

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem badClassLiveSource (X:Nat)(a p k e j:Term)
    (bad:D T Γ (badFormula X p k e j))(mem:D T Γ (classFormula X a p k e j)):
    D T Γ (graph liveProgram (v2 k a) (.num 1)):=by
  have ex:=badDescend X a p k e j bad mem
  apply existsCompileElimFresh (belowRel X) (args5 a p k e j) _ ex []
  intro y _ _ _ _
  let Δ:=Γ++[belowFormula X (.var y) a p k e j]
  have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  have hb:D T Δ (belowFormula X (.var y) a p k e j):=hyp (by simp [Δ])
  have b:=(belowRead X (.var y) a p k e j).mp hb
  exact classLiveGraph a (.var y) p k e j ((classRead X a p k e j).mp (weaken mem ext)).2
    ((classRead X (.var y) p k e j).mp b.1).2 b.2

theorem badClassHeadWeakSource (X:Nat)(a p k e f j:Term)
    (bad:D T Γ (badFormula X p k e j))(mem:D T Γ (classFormula X a p k e j))
    (head:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (graph rawLess (v2 e f) .zero):=
  classHeadWeakGraph a p k e f j ((classRead X a p k e j).mp mem).2
    (badClassLiveSource X a p k e j bad mem) head

theorem classLowerSubsetSource (X:Nat)(a p k e f j:Term)
    (mem:D T Γ (classFormula X a p k f j))(le:D T Γ (graph rawLess (v2 e f) .zero)):
    D T Γ (classFormula X a p k e j):=by
  have h:=(classRead X a p k f j).mp mem
  exact (classRead X a p k e j).mpr ⟨h.1,classLowerSubsetGraph a p k e f j h.2 le⟩

theorem classCutSource (X:Nat)(a b p k e f j:Term)
    (ac:D T Γ (classFormula X a p k e j))(bc:D T Γ (classFormula X b p k f j))
    (lt:D T Γ (graph rawLess (v2 a b) (.num 1))):
    D T Γ (classFormula X a p k f j):=by
  have h:=(classRead X a p k e j).mp ac
  exact (classRead X a p k f j).mpr ⟨h.1,classCutGraph a b p k e f j h.2 ((classRead X b p k f j).mp bc).2 lt⟩

theorem badClassLowerBoundSource (X:Nat)(a p k e f j:Term)
    (bad:D T Γ (badFormula X p k e j))(mem:D T Γ (classFormula X a p k e j))
    (head:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (badFormula X p k f j):=by
  have reverse:=badClassHeadWeakSource X a p k e f j bad mem head
  have nonempty:D T Γ ((Relation.ex (classRel X)).compile (args4 p k f j)):=by
    apply existsCompileIntro (classRel X) (args4 p k f j) a
    have m:=(classRead X a p k e j).mp mem
    exact (classRead X a p k f j).mpr ⟨m.1,classSelfBoundGraph a p k e j f m.2 head⟩
  apply badIntro X p k f j nonempty
  intro b
  let Δ:=Γ++[classFormula X b p k f j]
  have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  have bm:D T Δ (classFormula X b p k f j):=hyp (by simp [Δ])
  have bo:=classLowerSubsetSource X b p k e f j bm (weaken reverse ext)
  have desc:=badDescend X b p k e j (weaken bad ext) bo
  apply existsCompileElimFresh (belowRel X) (args5 b p k e j) _ desc []
  intro c _ _ _ _
  let Ξ:=Δ++[belowFormula X (.var c) b p k e j]
  have ext':∀ q∈Δ,q∈Ξ:=fun q h=>List.mem_append_left _ h
  have lower:D T Ξ (belowFormula X (.var c) b p k e j):=hyp (by simp [Ξ])
  have h:=(belowRead X (.var c) b p k e j).mp lower
  have cm:=classCutSource X (.var c) b p k e f j h.1 (weaken bm ext') h.2
  apply existsCompileIntro (belowRel X) (args5 b p k f j) (.var c)
  exact (belowRead X (.var c) b p k f j).mpr ⟨cm,h.2⟩

#print axioms badClassLiveSource
#print axioms badClassLowerBoundSource
end OrdinalProperties.Goodstein.Coded
