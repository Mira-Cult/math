import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRosterTools

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}
def args10 {A:Type}(a b c d e f g h i j:A):Fin 10→A:=Fin.cases a (args9 b c d e f g h i j)
def args11 {A:Type}(a b c d e f g h i j k:A):Fin 11→A:=Fin.cases a (args10 b c d e f g h i j k)
theorem refinementRepresentativeGraph (q p k e j m r f:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m))
    (kr:D T Γ (graph plus (v2 m k) r))
    (rf:D T Γ (graph slotProgram (v2 r q) f)):
    D T Γ (graph classProgram (args5 q q r f j) (.num 1)):=by
  let P_qc:=projected (n:=8) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=8) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=8) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=8) countProgram (args3 2 0 3) 5
  let P_kr:=projectedValueCheck (n:=8) plus (v2 5 2) 6
  let P_rf:=projectedValueCheck (n:=8) slotProgram (v2 6 0) 7
  let P_out:=projected (n:=8) classProgram (args5 0 0 6 7 4)
  let ts:=(args8 q p k e j m r f)
  have res:D T Γ (P_out.formula ts):=projectedRoster [P_qc,P_ql,P_qe,P_qm,P_kr,P_rf] P_out
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      have h_kr:=(projectedValue2Model plus xs 5 2 6).mp (h P_kr (by simp))
      change (xs 2)⊕ₚ(xs 5)=(xs 6) at h_kr
      have h_rf:=(projectedValue2Model slotProgram xs 6 0 7).mp (h P_rf (by simp))
      rw [slotProgramEq] at h_rf
      apply (projectedClassModel xs 0 0 6 7 4).mpr
      rw [←h_rf,←h_kr,←h_qm]
      exact classRepresentative _ _ _ _ _ h_qc h_ql h_qe) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm
      · exact (projectedValue2Read plus ts 5 2 6).mpr kr
      · exact (projectedValue2Read slotProgram ts 6 0 7).mpr rf)
  dsimp [P_out] at res;rw [projected5Formula] at res;exact res

#print axioms refinementRepresentativeGraph


theorem refinementHeadLessGraph (q p k e j m r f:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m))
    (kr:D T Γ (graph plus (v2 m k) r))
    (rf:D T Γ (graph slotProgram (v2 r q) f))
    (rl:D T Γ (graph liveProgram (v2 r q) (.num 1))):
    D T Γ (graph rawLess (v2 f e) (.num 1)):=by
  let P_qc:=projected (n:=8) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=8) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=8) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=8) countProgram (args3 2 0 3) 5
  let P_kr:=projectedValueCheck (n:=8) plus (v2 5 2) 6
  let P_rf:=projectedValueCheck (n:=8) slotProgram (v2 6 0) 7
  let P_rl:=projected (n:=8) liveProgram (v2 6 0)
  let P_small:=projected (n:=8) rawLess (v2 7 3)
  let ts:=(args8 q p k e j m r f)
  have res:D T Γ (P_small.formula ts):=projectedRoster [P_qc,P_ql,P_qe,P_qm,P_kr,P_rf,P_rl] P_small
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      have h_kr:=(projectedValue2Model plus xs 5 2 6).mp (h P_kr (by simp))
      change (xs 2)⊕ₚ(xs 5)=(xs 6) at h_kr
      have h_rf:=(projectedValue2Model slotProgram xs 6 0 7).mp (h P_rf (by simp))
      rw [slotProgramEq] at h_rf
      have t_rl:=h P_rl (by simp)
      dsimp [P_rl] at t_rl;rw [projected2Value] at t_rl
      have h_rl:=(liveProgramIff (xs 6) (xs 0)).mp t_rl
      dsimp [P_small];rw [projected2Value]
      rw [←h_rf,←h_kr] at *
      exact countRefinementHeadLess _ _ _ _ _ _ h_qc h_ql h_qe h_qm.symm h_rl) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm
      · exact (projectedValue2Read plus ts 5 2 6).mpr kr
      · exact (projectedValue2Read slotProgram ts 6 0 7).mpr rf
      · dsimp [P_rl];rw [projected2Formula];exact rl)
  dsimp [P_small] at res;rw [projected2Formula] at res;exact res

#print axioms refinementHeadLessGraph


theorem refinementPositiveGraph (q p k e j m:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m)):
    D T Γ (graph nonzeroTest (fun _=>m) (.num 1)):=by
  let P_qc:=projected (n:=6) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=6) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=6) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=6) countProgram (args3 2 0 3) 5
  let P_mn:=projected (n:=6) nonzeroTest (fun _=>5)
  let ts:=(args6 q p k e j m)
  have res:D T Γ (P_mn.formula ts):=projectedRoster [P_qc,P_ql,P_qe,P_qm] P_mn
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      apply (projectedNonzeroModel xs 5).mpr
      exact positiveLeadCount _ _ _ _ h_ql h_qe h_qm) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm)
  exact res

#print axioms refinementPositiveGraph


theorem refinementSubsetGraph (q p k e j m r f a:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m))
    (kr:D T Γ (graph plus (v2 m k) r))
    (mn:D T Γ (graph nonzeroTest (fun _=>m) (.num 1)))
    (ac:D T Γ (graph classProgram (args5 a q r f j) (.num 1))):
    D T Γ (graph classProgram (args5 a p k e j) (.num 1)):=by
  let P_qc:=projected (n:=9) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=9) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=9) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=9) countProgram (args3 2 0 3) 5
  let P_kr:=projectedValueCheck (n:=9) plus (v2 5 2) 6
  let P_mn:=projected (n:=9) nonzeroTest (fun _=>5)
  let P_ac:=projected (n:=9) classProgram (args5 8 0 6 7 4)
  let P_out:=projected (n:=9) classProgram (args5 8 1 2 3 4)
  let ts:=(args9 q p k e j m r f a)
  have res:D T Γ (P_out.formula ts):=projectedRoster [P_qc,P_ql,P_qe,P_qm,P_kr,P_mn,P_ac] P_out
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      have h_kr:=(projectedValue2Model plus xs 5 2 6).mp (h P_kr (by simp))
      change (xs 2)⊕ₚ(xs 5)=(xs 6) at h_kr
      have h_mn:=(projectedNonzeroModel xs 5).mp (h P_mn (by simp))
      have h_ac:= (projectedClassModel xs 8 0 6 7 4).mp (h P_ac (by simp))
      apply (projectedClassModel xs 8 1 2 3 4).mpr
      rw [←h_kr] at h_ac
      exact classSubsetRefined _ _ _ _ _ _ _ h_qc h_qe _ h_qm.symm h_mn h_ac) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm
      · exact (projectedValue2Read plus ts 5 2 6).mpr kr
      · exact mn
      · dsimp [P_ac];rw [projected5Formula];exact ac)
  dsimp [P_out] at res;rw [projected5Formula] at res;exact res

#print axioms refinementSubsetGraph


theorem refinementDownGraph (q p k e j m r f a b w:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m))
    (kr:D T Γ (graph plus (v2 m k) r))
    (mn:D T Γ (graph nonzeroTest (fun _=>m) (.num 1)))
    (small:D T Γ (graph rawLess (v2 f e) (.num 1)))
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (al:D T Γ (graph liveProgram (v2 k a) (.num 1)))
    (ae:D T Γ (graph slotProgram (v2 k a) e))
    (aw:D T Γ (graph countProgram (args3 k a e) w))
    (amin:D T Γ (graph leProgram (v2 m w) (.num 1)))
    (bc:D T Γ (graph classProgram (args5 b q r f j) (.num 1)))
    (lt:D T Γ (graph rawLess (v2 a b) (.num 1))):
    D T Γ (graph classProgram (args5 a q r f j) (.num 1)):=by
  let P_qc:=projected (n:=11) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=11) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=11) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=11) countProgram (args3 2 0 3) 5
  let P_kr:=projectedValueCheck (n:=11) plus (v2 5 2) 6
  let P_mn:=projected (n:=11) nonzeroTest (fun _=>5)
  let P_small:=projected (n:=11) rawLess (v2 7 3)
  let P_ac:=projected (n:=11) classProgram (args5 8 1 2 3 4)
  let P_al:=projected (n:=11) liveProgram (v2 2 8)
  let P_ae:=projectedValueCheck (n:=11) slotProgram (v2 2 8) 3
  let P_aw:=projectedValueCheck (n:=11) countProgram (args3 2 8 3) 10
  let P_amin:=projected (n:=11) leProgram (v2 5 10)
  let P_bc:=projected (n:=11) classProgram (args5 9 0 6 7 4)
  let P_lt:=projected (n:=11) rawLess (v2 8 9)
  let P_out:=projected (n:=11) classProgram (args5 8 0 6 7 4)
  let ts:=(args11 q p k e j m r f a b w)
  have res:D T Γ (P_out.formula ts):=projectedRoster [P_qc,P_ql,P_qe,P_qm,P_kr,P_mn,P_small,P_ac,P_al,P_ae,P_aw,P_amin,P_bc,P_lt] P_out
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      have h_kr:=(projectedValue2Model plus xs 5 2 6).mp (h P_kr (by simp))
      change (xs 2)⊕ₚ(xs 5)=(xs 6) at h_kr
      have h_mn:=(projectedNonzeroModel xs 5).mp (h P_mn (by simp))
      have t_small:=h P_small (by simp)
      dsimp [P_small] at t_small;rw [projected2Value] at t_small
      have h_small:=t_small
      have h_ac:= (projectedClassModel xs 8 1 2 3 4).mp (h P_ac (by simp))
      have t_al:=h P_al (by simp)
      dsimp [P_al] at t_al;rw [projected2Value] at t_al
      have h_al:=(liveProgramIff (xs 2) (xs 8)).mp t_al
      have h_ae:=(projectedValue2Model slotProgram xs 2 8 3).mp (h P_ae (by simp))
      rw [slotProgramEq] at h_ae
      have h_aw:=(projectedValue3Model countProgram xs 2 8 3 10).mp (h P_aw (by simp))
      rw [countProgramEq] at h_aw
      have t_amin:=h P_amin (by simp)
      dsimp [P_amin] at t_amin;rw [projected2Value] at t_amin
      have h_amin:=(leProgramIff (xs 5) (xs 10)).mp t_amin
      have h_bc:= (projectedClassModel xs 9 0 6 7 4).mp (h P_bc (by simp))
      have t_lt:=h P_lt (by simp)
      dsimp [P_lt] at t_lt;rw [projected2Value] at t_lt
      have h_lt:=t_lt
      apply (projectedClassModel xs 8 0 6 7 4).mpr
      rw [←h_kr] at h_bc ⊢
      exact classRefinedDown _ _ _ _ _ _ _ _ _ h_qc h_qe h_qm.symm h_mn h_small h_ac h_al h_ae (h_aw.symm ▸ h_amin) h_bc h_lt) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm
      · exact (projectedValue2Read plus ts 5 2 6).mpr kr
      · exact mn
      · dsimp [P_small];rw [projected2Formula];exact small
      · dsimp [P_ac];rw [projected5Formula];exact ac
      · dsimp [P_al];rw [projected2Formula];exact al
      · exact (projectedValue2Read slotProgram ts 2 8 3).mpr ae
      · exact (projectedValue3Read countProgram ts 2 8 3 10).mpr aw
      · dsimp [P_amin];rw [projected2Formula];exact amin
      · dsimp [P_bc];rw [projected5Formula];exact bc
      · dsimp [P_lt];rw [projected2Formula];exact lt)
  dsimp [P_out] at res;rw [projected5Formula] at res;exact res

#print axioms refinementDownGraph

end OrdinalProperties.Goodstein.Coded
