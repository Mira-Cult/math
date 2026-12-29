import SourceProofTransport.Source.StockGroundApplications
import SourceProofTransport.Source.StockKnownNumberTotal
import SourceProofTransport.Source.StockTheorySourceView
import SourceProofTransport.Source.StockFiniteFormulaType

/-! Ground signed roster typecheck from actual issued finite source
syntax and exact nominal ownership. No proof-readback evaluation. -/
namespace StockSourceRoofWell
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockKnownNumberTotal
open StockFiniteFormulaType

theorem frame (c : Ctx) (ν : Names) (h : GroundNames ν) :
    Fits c.length [] c ν := by
  intro s i fit _
  obtain ⟨n,e⟩ := h s i
  rw [e]
  exact .p (of_decide_eq_true fit)

theorem guards {c : Ctx} {ν : Names} (h : GroundNames ν) (fit : 1 < c.length) :
    typed c.length (StockNominalShells.guardsAt ν c) := by
  intro x mem
  unfold StockNominalShells.guardsAt at mem
  obtain ⟨j,hj,body⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,_,row⟩ := List.mem_map.mp body
  subst x
  let s := SortTy.ofLevel j
  have le : s.level < c.length := by
    change (SortTy.ofLevel j).level < _
    rw [SortTy.level_ofLevel]
    exact List.mem_range.mp hj
  obtain ⟨n,e⟩ := h s i
  change OK c.length [] (.guard s (ν s i)) .fm
  rw [e]
  exact guard fit le (.p le)

theorem nominalRoof {c : Ctx} {ν : Names} {q : Seq}
    (h : GroundNames ν) (fit : 1 < c.length) (typedq : q.wf c = true) :
    well c.length (StockNominalShells.bracket ν c q) = true := by
  rw [well_iff]
  intro x mem
  unfold StockNominalShells.bracket at mem
  have typedq' := Bool.and_eq_true_iff.mp typedq
  have g := guards h fit
  have F := frame c ν h
  rcases List.mem_append.mp mem with h' | tail
  · rcases List.mem_append.mp h' with s | in'
    · exact g x s
    · obtain ⟨f,mem',e⟩ := List.mem_map.mp in'
      subst x
      exact F.form fit rfl (List.all_eq_true.mp typedq'.1 _ mem')
  · obtain ⟨f,mem',e⟩ := List.mem_map.mp tail
    subst x
    exact F.form fit rfl (List.all_eq_true.mp typedq'.2 _ mem')

theorem issued {R : Root} {path : Site} (s : Sealed R path) (fit : 1 < s.request.context.length) :
    well s.request.context.length s.request.target = true := by
  obtain ⟨N,q,_,infer',a⟩ := StockTheorySourceView.ownView s
  have checked := Z3Source.OpenWf.checked infer'
  rw [a.roof]
  exact nominalRoof (nominalGround s.request.scope) fit (a.context.symm ▸ checked)

end StockSourceRoofWell
