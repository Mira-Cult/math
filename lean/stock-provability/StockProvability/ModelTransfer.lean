import StockProvability.HenkinPRA
import StockProvability.Checker

/-! Convert arbitrary-model numerical proof-checker operations into
literal Stock provability laws. Each numerical law is stated
separately; the formalized logical argument never assumes standard
proof codes when proving a represented provability implication. -/
namespace StockProvability.ModelTransfer
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics Aperture.PRA
open StockProvability.Representation
open StockProvability.Logic StockProvability.Checker
noncomputable section

theorem graphAccept (B : Base) (q : PR 1) (p : NumTm) :
    Graph B.table q (terms p Fin.elim0) (.succ .zero) ↔
      at1 q (Numerics.lit B p)=O := by
  rw [correct (B:=B),liftArgs,lit_next,lit_zero]
  have e : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [e]
  change at1 q (Numerics.lit B p)=Numerics.S 0 ↔ _
  rw [←praZero B,←praSucc]
  rfl

theorem boxTruth (g : Nat) (M : Henkin (g+2)) (a : Sentence (g+2)) :
    let B : Base := ⟨g+2,by omega,M⟩
    M.truth (box g a).form ↔ ∃ p : Q B, at1 (checker g a) p=O := by
  let B : Base := ⟨g+2,by omega,M⟩
  change M.truth (.neg (noAccept (checker g a))) ↔ ∃ p : Q B, at1 (checker g a) p=O
  rw [Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],noAcceptWf (by omega) _⟩,
    noAcceptSays M (by omega)]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Classical.not_forall.mp h
    exact ⟨Numerics.lit B p,(graphAccept B _ _).mp (Classical.byContradiction hp)⟩
  · rintro ⟨p,hp⟩ h
    apply h (raw p)
    apply (graphAccept B _ _).mpr
    rw [lit_raw]
    exact hp

def MPCheckerLaw (g : Nat) : Prop :=
  ∀ a b : Sentence (g+2), ∀ B : Base, ∀ p q : Q B,
    at1 (checker g (implies a b)) p=O →
    at1 (checker g a) q=O →
    ∃ r : Q B, at1 (checker g b) r=O

def PositiveCheckerLaw (g : Nat) : Prop :=
  ∀ a : Sentence (g+2), ∀ B : Base, ∀ p : Q B,
    at1 (checker g a) p=O →
    ∃ q : Q B, at1 (checker g (box g a)) q=O

theorem distribution (g : Nat) (law : MPCheckerLaw g) (a b : Sentence (g+2)) :
    Prov (implies (box g (implies a b)) (implies (box g a) (box g b))) := by
  apply truthProv
  intro M
  apply (implicationTruth M _ _).mpr
  intro hp
  apply (implicationTruth M _ _).mpr
  intro hq
  obtain ⟨p,e⟩ := (boxTruth g M _).mp hp
  obtain ⟨q,f⟩ := (boxTruth g M _).mp hq
  exact (boxTruth g M _).mpr (law _ _ _ _ _ e f)

theorem introspect (g : Nat) (law : PositiveCheckerLaw g) (a : Sentence (g+2)) :
    Prov (implies (box g a) (box g (box g a))) := by
  apply truthProv
  intro M
  apply (implicationTruth M _ _).mpr
  intro h
  obtain ⟨p,e⟩ := (boxTruth g M _).mp h
  exact (boxTruth g M _).mpr (law _ _ _ e)

theorem second (g : Nat) (mp : MPCheckerLaw g) (pos : PositiveCheckerLaw g)
    (diag : ∃ G, Prov (implies G (implies (box g G) (contradiction g))) ∧
      Prov (implies (implies (box g G) (contradiction g)) G))
    (consistent : ¬Prov (contradiction g)) : ¬Prov (con g) := by
  exact StockProvability.Logic.second
    ⟨necessitate g,distribution g mp,introspect g pos,diag⟩ consistent (con g)
    (consistencyMeans g)

#print axioms boxTruth
#print axioms distribution
#print axioms introspect
#print axioms second
end
end StockProvability.ModelTransfer
