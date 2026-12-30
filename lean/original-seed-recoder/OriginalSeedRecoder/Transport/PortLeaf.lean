import OriginalSeedRecoder.Transport.PortCompreQuote
import OriginalSeedRecoder.Transport.SourceSubstCase

/-! The comprehension branch is dispatched by exactly the same transport operation as equality elimination. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
def part24 (T : Operation) : Slice where
  glue := joint (fun _ _ _ h _ _ v _ e _ g n _ b =>
    appAt (fetchAt g (head b)) (Package.compCert T v g e n (F h) (G h)))

theorem step24via (T : Operation) (M : Type) [Ops M] [Model M]
    (qT : ReadsOperation T M) (sT : SetCase T M) : Step M 24 (part24 T) := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨ctx,level,bound,ok,en,_,nums,_,suc⟩ := ready
  obtain ⟨⟨hs,wf⟩,r⟩ := (Checker.rule24 c h p q _).mp (pos good.2).symm
  rw [restrictR r] at suc
  rw [costEq (scan24 h p q),descHeight] at bound
  have norm := data24 ((Checker.shape (t:=24) (by decide) (by decide) h p q).mp good.1).1
  have lim : F h ≤ₚ v := by rw [level] at hs;exact lePred (lePred hs)
  have rT := Package.quoted (T:=T) (U:=T) (M:=M) qT
  rw [Done,emit24]
  simp only [part24,joint,readReq,premise,taskN,nodeN,requestN,rT,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  exact Package.compT (T:=T) (fun {_ _ _ _ _ _ _ _ _ _ _} => sT) ok lim bound ctx wf norm nums

#print axioms step24via
end Aperture.PRA.Finite.Expr.Plain
