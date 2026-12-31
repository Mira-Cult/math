import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordChecks
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericCompare
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullObject.Words (packedPush)
open ClassicalBuchholz.DecoratedWordNumeric
open Aperture.PRA (at2)
noncomputable section
variable {B : Base}

private theorem zeroNeOne : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by
  rw [Aperture.PRA.O,succExact,zeroExact]
  exact (S_ne_zero _).symm

theorem memberExact (M : Membership B) :
    ∀ w a, M.has w a ↔ ModelSyntax.member a w=Aperture.PRA.O := by
  apply strongInduction (P:=fun w=>∀ a,M.has w a↔ModelSyntax.member a w=Aperture.PRA.O)
  · apply allQ
    let h:=(root.next .nat).next .nat
    let w:=(Term.here B base).old (s:=.nat)
    let a:=Term.here B (ext .nat base)
    let c:=same (Term.two memberPR a w) (Term.fixed h (Aperture.PRA.O : Q B))
    let v:=M.visible h w a
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih a
    rcases word w with e|⟨h,t,rfl⟩
    · subst w
      rw [←zeroExact B,ModelSyntax.memberZero,zeroExact B]
      have z : (0:Q B)≠Aperture.PRA.O := zeroExact B ▸ zeroNeOne
      simp [M.zero,z]
    · rw [←packedPush,ModelSyntax.memberCons,packedPush,M.cons,ih t (tail_lt _ _)]
      by_cases e:a=h
      · simp [e]
      · simp [e,Ne.symm e]

theorem memberBound (M : Membership B) : ∀ w a,M.has w a→a<w := by
  apply strongInduction (P:=fun w=>∀ a,M.has w a→a<w)
  · apply allQ
    let h:=(root.next .nat).next .nat
    let w:=(Term.here B base).old (s:=.nat)
    let a:=Term.here B (ext .nat base)
    exact Form.arr (M.visible h w a) (seenLt a w)
  · intro w ih a h
    rcases word w with e|⟨i,t,rfl⟩
    · exact (M.zero a (e ▸ h)).elim
    · rcases (M.cons _ _ _).mp h with e|h
      · subst a
        exact lt_s (first_le i t)
      · exact Numerics.lt_trans (ih t (tail_lt _ _) a h) (tail_lt _ _)

theorem supportExactPR (M : Membership B) :
    ∀ w a,History.support M a w ↔ ModelSyntax.support a w=Aperture.PRA.O := by
  apply strongInduction (P:=fun w=>∀ a,History.support M a w↔ModelSyntax.support a w=Aperture.PRA.O)
  · apply allQ
    let h:=(root.next .nat).next .nat
    let w:=(Term.here B base).old (s:=.nat)
    let a:=Term.here B (ext .nat base)
    let c:=same (Term.two supportPR a w) (Term.fixed h (Aperture.PRA.O : Q B))
    let v:=History.supportSeen M h a w
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih a
    rcases word w with e|⟨h,t,rfl⟩
    · subst w
      have no : ¬ History.support M a 0 := by rintro ⟨b,h,_⟩;exact M.zero b h
      rw [←zeroExact B,ModelSyntax.supportZero]
      simpa only [zeroExact B] using (show History.support M a 0↔(Aperture.PRA.Z:Q B)=Aperture.PRA.O from ⟨fun h=>(no h).elim,fun h=>(zeroNeOne h).elim⟩)
    · have eq : History.support M a (push h t)↔M.has h a∨History.support M a t := by
        constructor
        · rintro ⟨b,hb,ha⟩
          rcases (M.cons _ _ _).mp hb with e|h
          · exact .inl (e.symm ▸ ha)
          · exact .inr ⟨b,h,ha⟩
        · rintro (ha|⟨b,hb,ha⟩)
          · exact ⟨h,(M.cons _ _ _).mpr (.inl rfl),ha⟩
          · exact ⟨b,(M.cons _ _ _).mpr (.inr hb),ha⟩
      rw [←packedPush,ModelSyntax.supportCons,packedPush,eq,memberExact M,ih t (tail_lt _ _)]
      by_cases e:ModelSyntax.member a h=Aperture.PRA.O <;> simp [e]

theorem supportBoundPR (M : Membership B) (a w : Q B) :
    History.support M a w→a<w := by
  rintro ⟨b,hb,ha⟩
  exact Numerics.lt_trans (memberBound M b a ha) (memberBound M w b hb)

theorem digitExact (D : DigitMap B) : ∀ w,D.val w (ModelSyntax.digit w) := by
  apply strongInduction (P:=fun w=>D.val w (ModelSyntax.digit w))
  · let h:=root.next .nat
    let w:=Term.here B base
    exact D.visible h w (Term.two digitPR (Term.fixed h (Aperture.PRA.Z : Q B)) w)
  · intro w ih
    rcases word w with e|⟨h,t,rfl⟩
    · subst w
      rw [←zeroExact B,ModelSyntax.digitZero,zeroExact B]
      exact (D.zero _).mpr rfl
    · rw [←packedPush,ModelSyntax.digitCons,packedPush,packedPush]
      exact (D.pushIff _ _ _).mpr ⟨ModelSyntax.digit t,ih t (tail_lt _ _),rfl⟩
#print axioms memberExact
#print axioms memberBound
#print axioms supportExactPR
#print axioms supportBoundPR
#print axioms digitExact
end
end FiniteOrderAnalysis.HenkinDecoratedWords
