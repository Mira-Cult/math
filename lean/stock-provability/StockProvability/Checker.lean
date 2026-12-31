import StockProvability.Representation
import StockProvability.Logic
import FiniteOrderAnalysis.Internal.ApertureDiagramStandard
import PrimitiveDescent.Internal.PRDescentReviewChecker

/-! D1 is verified for the exact native numerical proof checker,
not merely for an abstract provability predicate. The remaining
uniform internal D2/D3 and diagonal syntax are separate obligations. -/
namespace StockProvability.Checker
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names
open StockProvability.Representation StockProvability.Logic
open Aperture.Graded.PrimitiveDescent
noncomputable section

def checker (g : Nat) (a : Sentence (g+2)) : PR 1 :=
  DescentReview.Q.accepts (Aperture.Code.constant g) Walk.arg ⟨[],[a.form]⟩

def box (g : Nat) (a : Sentence (g+2)) : Sentence (g+2) :=
  ⟨.neg (noAccept (checker g a)),noAcceptWf (by omega) _⟩

def contradiction (g : Nat) : Sentence (g+2) :=
  ⟨.eqN .zero (.succ .zero), rfl⟩

def con (g : Nat) : Sentence (g+2) :=
  ⟨noAccept (checker g (contradiction g)),noAcceptWf (by omega) _⟩

theorem checked (g : Nat) (a : Sentence (g+2)) (p : Pf)
    (h : infer (Ctx.empty (g+2)) p=some ⟨[],[a.form]⟩) :
    Aperture.Code.unary (checker g a) (Walk.proof p)=1 := by
  apply (DescentReview.Q.accepts_iff _ _ _ _).mpr
  rw [Aperture.Code.constEq,Walk.argE]
  exact (DescentReview.Read.check_ok _ _ _).mpr ⟨p,rfl,h⟩

theorem necessitate (g : Nat) (a : Sentence (g+2)) (h : Prov a) : Prov (box g a) := by
  obtain ⟨p,hp⟩ := h
  let q := checker g a
  let n := Walk.proof p
  have hq : Aperture.Code.unary q n=1 := checked g a p hp
  apply truthProv
  intro M
  change M.truth (.neg (noAccept q))
  apply (Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],noAcceptWf (by omega) _⟩).mpr
  intro hfalse
  have e := (noAcceptSays M (by omega) q).mp hfalse (Aperture.Names.numeral n)
  apply e
  have he := Aperture.Names.agrees M (by omega) q (Aperture.Bridge.cons n Fin.elim0)
  change Graph M q (Aperture.Names.quoteVec (Aperture.Bridge.cons n Fin.elim0))
    (Aperture.Names.numeral (Aperture.Code.unary q n)) at he
  rw [hq,Aperture.Names.quoteCons] at he
  have ez : Aperture.Names.quoteVec (Fin.elim0 : Fin 0 → Nat)=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [ez] at he
  exact he

theorem consistencyMeans (g : Nat) :
    Prov (implies (con g) (implies (box g (contradiction g)) (contradiction g))) := by
  apply truthProv
  intro M
  apply (implicationTruth M _ _).mpr
  intro hc
  apply (implicationTruth M _ _).mpr
  intro hb
  change M.truth (.neg (noAccept (checker g (contradiction g)))) at hb
  exact False.elim (((Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],
    noAcceptWf (by omega) _⟩).mp hb) hc)

#print axioms necessitate
#print axioms consistencyMeans
end
end StockProvability.Checker
