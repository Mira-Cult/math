import StockProvability.DiagonalSyntax

namespace StockProvability.DiagonalSemantics
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics Aperture.PRA
open Aperture.Graded.PrimitiveDescent
open StockProvability.Representation
open StockProvability.Logic StockProvability.Checker
open StockProvability.ModelTransfer StockProvability.DiagonalSyntax
noncomputable section

theorem noAcceptTemplateShape {k : Nat} (hk : 2≤k) (p : PR 2) (x : NumTm) :
    Shape k (noAcceptTemplate p x) := by
  exact ⟨by change 0<k; omega,graphShape hk _ _ _⟩

theorem noAcceptTemplateTruth {k : Nat} (M : Henkin k) (hk : 2≤k) (p : PR 2) (x : NumTm) :
    M.truth (noAcceptTemplate p x) ↔
      ∀ u : NumTm, ¬Graph M p (terms u (terms x Fin.elim0)) (.succ .zero) := by
  unfold noAcceptTemplate
  apply Says.everyN
  · intro u _
    change M.truth (.neg (fill 0 u (represent p _ _))) ↔ _
    rw [fillRep,termsMap,termsMap,slotZero,Aperture.Names.strip]
    have e : (fun i : Fin 0 => slot 0 u (Fin.elim0 i))=Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [e]
    have ez : slot 0 u (.succ .zero)=.succ .zero := rfl
    rw [ez]
    exact Says.neg (Says.same _) (Shape.ready (x:=.neg _) (graphShape hk _ _ _))
  · exact Shape.ready (noAcceptTemplateShape hk p x)

theorem bodyTemplateTruth {k : Nat} (M : Henkin k) (hk : 2≤k) (q : PR 1) (p : PR 2) (x : NumTm) :
    M.truth (bodyTemplate q p x) ↔
      ∃ y : NumTm, Graph M q (terms x Fin.elim0) y ∧ M.truth (noAcceptTemplate p y) := by
  unfold bodyTemplate
  apply Says.someN
  · intro y _
    change M.truth (.and (fill 0 y (represent q _ _)) (fill 0 y (noAcceptTemplate p (.var 0)))) ↔ _
    rw [fillRep,termsMap,Aperture.Names.strip,slotZero,fillNoAcceptTemplate,slotZero]
    have e : (fun i : Fin 0 => slot 0 y (Fin.elim0 i))=Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [e]
    exact Says.conj (Says.same _) (Says.same _) (Shape.ready ⟨graphShape hk _ _ _,noAcceptTemplateShape hk _ _⟩)
  · exact Shape.ready ⟨by change 0<k; omega,graphShape hk _ _ _,noAcceptTemplateShape hk _ _⟩

theorem graphAccept2 (B : Base) (p : PR 2) (x y : NumTm) :
    Graph B.table p (terms x (terms y Fin.elim0)) (.succ .zero) ↔
      at2 p (Numerics.lit B x) (Numerics.lit B y)=O := by
  rw [correct (B:=B),liftArgs,liftArgs,lit_next,lit_zero]
  have e : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [e]
  change at2 p (Numerics.lit B x) (Numerics.lit B y)=Numerics.S 0 ↔ _
  rw [←praZero B,←praSucc]
  rfl

/-- Stability of the variable-formula numerical checker at a fixed
canonical formula code, on arbitrary model proof codes. -/
def CodeCheckerLaw (g : Nat) : Prop :=
  ∀ a : Sentence (g+2), ∀ B : Base, ∀ p : Q B,
    at2 (checkerByCode g) p (Numerics.lit B (Aperture.Names.numeral (Walk.form a.form))) =
    at1 (checker g a) p

theorem noAcceptOfEqual (g : Nat) (law : CodeCheckerLaw g) (M : Henkin (g+2))
    (a : Sentence (g+2)) (x : NumTm)
    (hx : Equal M x (Aperture.Names.numeral (Walk.form a.form))) :
    M.truth (noAcceptAt g x) ↔ M.truth (noAccept (checker g a)) := by
  let B : Base := ⟨g+2,by omega,M⟩
  rw [noAcceptAt,noAcceptTemplateTruth M (by omega),noAcceptSays M (by omega)]
  have eq : Numerics.lit B x = Numerics.lit B (Aperture.Names.numeral (Walk.form a.form)) :=
    lit_eq.mpr hx
  constructor
  · intro h u hu
    apply h u
    apply (graphAccept2 B _ _ _).mpr
    rw [eq,law]
    exact (graphAccept B _ _).mp hu
  · intro h u hu
    apply h u
    apply (graphAccept B _ _).mpr
    have e := (graphAccept2 B _ _ _).mp hu
    rw [eq,law] at e
    exact e

theorem GTruth (g : Nat) (law : CodeCheckerLaw g) (M : Henkin (g+2)) :
    M.truth (StockProvability.DiagonalSyntax.G g).form ↔ M.truth (noAccept (checker g (StockProvability.DiagonalSyntax.G g))) := by
  change M.truth (bodyTemplate diagonalCode (checkerByCode g)
    (Aperture.Names.numeral (d g))) ↔ _
  rw [bodyTemplateTruth M (by omega)]
  have e := Aperture.Names.agrees M (by omega) diagonalCode (Aperture.Bridge.cons (d g) Fin.elim0)
  change Graph M diagonalCode (quoteVec (Aperture.Bridge.cons (d g) Fin.elim0))
    (Aperture.Names.numeral (Aperture.Code.unary diagonalCode (d g))) at e
  rw [codeG,quoteCons] at e
  have ez : quoteVec (Fin.elim0 : Fin 0 → Nat)=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [ez] at e
  constructor
  · rintro ⟨y,hy,hn⟩
    exact (noAcceptOfEqual g law M (StockProvability.DiagonalSyntax.G g) y (unique (by omega) hy e)).mp hn
  · intro h
    exact ⟨_,e,(noAcceptOfEqual g law M (StockProvability.DiagonalSyntax.G g) _ (Equal.refl (by omega) _)).mpr h⟩

theorem noContradiction (g : Nat) (M : Henkin (g+2)) :
    ¬M.truth (contradiction g).form := by
  intro h
  exact notZero M (by omega) .zero (Equal.symm (by omega) h)

theorem diagonal (g : Nat) (law : CodeCheckerLaw g) :
    ∃ X, Prov (implies X (implies (box g X) (contradiction g))) ∧
      Prov (implies (implies (box g X) (contradiction g)) X) := by
  refine ⟨StockProvability.DiagonalSyntax.G g,?_,?_⟩
  · apply truthProv
    intro M
    apply (implicationTruth M _ _).mpr
    intro h
    apply (implicationTruth M _ _).mpr
    intro hb
    have n := (GTruth g law M).mp h
    change M.truth (.neg (noAccept (checker g (StockProvability.DiagonalSyntax.G g)))) at hb
    exact False.elim (((Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],
      noAcceptWf (by omega) _⟩).mp hb) n)
  · apply truthProv
    intro M
    apply (implicationTruth M _ _).mpr
    intro h
    apply (GTruth g law M).mpr
    apply Classical.byContradiction
    intro hn
    have hb : M.truth (box g (StockProvability.DiagonalSyntax.G g)).form := by
      change M.truth (.neg (noAccept (checker g (StockProvability.DiagonalSyntax.G g))))
      exact (Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],
        noAcceptWf (by omega) _⟩).mpr hn
    exact noContradiction g M ((implicationTruth M _ _).mp h hb)

#print axioms GTruth
#print axioms diagonal
end
end StockProvability.DiagonalSemantics
