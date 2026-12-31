import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullHenkinFrame
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullPaddedOrder

/-! Literal object Z₂ theorem for the actual PR presentation of the
ordinary generalized ω-index Buchholz countable order. The ν-fixedpoint
preservation, all structural checks and the numerical padding transfer
are proved in arbitrary named Henkin models of the original Stock
calculus; the final endpoint uses the source completeness theorem. -/
set_option autoImplicit false
open scoped Classical
namespace ClassicalBuchholz.FullObject
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinExponentOrder
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare ClassicalBuchholz.FullObject.Generators
open ClassicalBuchholz.FullObject.Legality ClassicalBuchholz.FullObject.Exposure
open ClassicalBuchholz.FullObject.Words ClassicalBuchholz.FullObject.Frame
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}

theorem allWordWF (B : Base) : NoBad B (Restrict Legal Less) := by
  have wf := principalWF B
  let W := wordSpec (B:=B) (P:=PLegal) plSeen
  have wt : NoBad B (Guard W (fun _=>True)) :=
    exponentNoBad W (restrictVisible plSeen pbSeen) wf
      (fun a b c h g=>⟨h.1,g.2.1,pTrans h.2.2 g.2.2⟩)
      (fun a b h g=>pIrrefl _ (pTrans h.2.2 g.2.2))
  rintro ⟨A,⟨x,hx⟩,step⟩
  have mv : VisibleMap B flatten := fun _ t=>Term.one flattenPR t
  obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=fun _=>True) (trueVisible B) mv)).comprehension B.enough
  have cv (w : Q B) : Mem B C w ↔ mapImage B A (fun _=>True) flatten w :=
    by simpa only [Mem,lit_raw] using hC (raw w)
  apply wt
  refine ⟨C,⟨flatten x,(cv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,_,rfl⟩ := (cv w).mp hw
  obtain ⟨q,hq,hqP,hpP,hqp⟩ := step p hp
  have gg (t : Q B) (h : Legal t) : Good PLegal (flatten t) := by
    unfold Good
    rw [flattenRoundtrip]
    exact ⟨h,fun r er=>(exLegal t 0 r h er).1⟩
  have gq := gg q hqP
  have gp := gg p hpP
  refine ⟨flatten q,(cv _).mpr ⟨q,hq,trivial,rfl⟩,gq,gp,trivial,trivial,gq,gp,?_⟩
  rw [flattenRoundtrip,flattenRoundtrip]
  exact hqp

def Valid (x : Q B) := one FullNumeric.countableValidPR x=S 0

theorem validLegal (x : Q B) (h : Valid x) : Legal x := by
  unfold Valid at h
  change Aperture.PRA.at1 FullNumeric.countableValidPR x=Numerics.S 0 at h
  unfold FullNumeric.countableValidPR Aperture.PRA.at1 at h
  rw [Aperture.PRA.Packed.eqIfE'] at h
  simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero] at h
  by_cases g : legal x=Aperture.PRA.S Aperture.PRA.Z
  · unfold Legal
    rw [succExact,zeroExact] at g
    exact g
  · change ¬Aperture.PRA.at1 FullNumeric.legalPR x=Aperture.PRA.S Aperture.PRA.Z at g
    rw [ite_eq_right g,zeroExact] at h
    exact False.elim (S_ne_zero _ h.symm)

theorem paddedRelation (a b : Q B) :
    below FullNumeric.paddedCompare a b ↔
      if Valid a then Valid b ∧ Less a b else Valid b ∨ a < b := by
  change Aperture.PRA.at2 FullNumeric.paddedCompare a b=Numerics.S 0 ↔ _
  unfold Aperture.PRA.at2 FullNumeric.paddedCompare
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,succExact,zeroExact]
  change (if Valid a then _ else _)=Numerics.S 0 ↔ _
  by_cases ha : Valid a
  · rw [ite_eq_left ha,ite_eq_left ha,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
      Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl,succExact,zeroExact]
    change (if Valid b then FullNumeric.ModelSyntax.compare a b else 0)=Numerics.S 0 ↔ _
    by_cases hb : Valid b
    · simp [hb,Less]
    · simp [hb,Ne.symm (S_ne_zero (0:Q B))]
  · rw [ite_eq_right ha,ite_eq_right ha,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.zero,
      Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl,succExact,zeroExact]
    change (if Valid b then Numerics.S 0 else _) = Numerics.S 0 ↔ _
    by_cases hb : Valid b
    · simp [hb]
    · rw [ite_eq_right hb]
      by_cases h : a < b
      · rw [Aperture.PRA.Packed.ltIfYes]
        · simp [hb,h,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
        · simp only [Aperture.PRA.Equations.proj]
          exact (packedLT a b).mpr h
      · rw [Aperture.PRA.Packed.ltIfNo]
        · simp [hb,h,Aperture.PRA.Equations.zero,zeroExact,Ne.symm (S_ne_zero (0:Q B))]
        · simp only [Aperture.PRA.Equations.proj]
          apply (packedLE b a).mpr
          rcases Numerics.trichotomy a b with l|e|r
          · exact False.elim (h l)
          · rw [e]; exact Numerics.le_refl _
          · exact Numerics.lt_le r

theorem paddedNoBad (B : Base) : NoBad B (below FullNumeric.paddedCompare) := by
  rintro ⟨A,⟨x,hx⟩,step⟩
  have everyValid : ∀ x, Mem B A x → Valid x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    let P (x : Q B) := Mem B A x ∧ ¬Valid x
    have vis : UnaryVisible B P := fun hr t=>Form.conj (memVisible A hr t)
      (same (Term.one FullNumeric.countableValidPR t) (Term.fixed hr (S 0))).neg
    obtain ⟨a,⟨ha,hv⟩,hm⟩ := minimal (natNoBad B) vis (show ∃ x,P x from ⟨x,hx,h⟩)
    obtain ⟨b,hb,hl⟩ := step a ha
    have e := (paddedRelation b a).mp hl
    by_cases hV : Valid b
    · rw [ite_eq_left hV] at e
      exact hv e.1
    · rw [ite_eq_right hV] at e
      rcases e with e|e
      · exact hv e
      · exact hm b ⟨hb,hV⟩ e
  apply allWordWF B
  refine ⟨A,⟨x,hx⟩,?_⟩
  intro a ha
  obtain ⟨b,hb,hl⟩ := step a ha
  have e := (paddedRelation b a).mp hl
  rw [ite_eq_left (everyValid b hb)] at e
  exact ⟨b,hb,validLegal _ (everyValid b hb),validLegal _ (everyValid a ha),e.2⟩

/-- A literal accepted Stock proof of the original represented
well-order sentence for the exact PR comparator. -/
theorem omegaIndexStock :
    ∃ q : Pf, infer (Ctx.empty 2) q=some ⟨[],[WO (formula FullNumeric.paddedCompare)]⟩ :=
  noBadStock (k:=2) (by decide) FullNumeric.paddedCompare (fun M=>paddedNoBad ⟨2,by decide,M⟩)

#print axioms allWordWF
#print axioms paddedNoBad
#print axioms omegaIndexStock
end
end ClassicalBuchholz.FullObject
