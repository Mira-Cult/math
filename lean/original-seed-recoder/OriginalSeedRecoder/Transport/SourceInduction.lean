import OriginalSeedRecoder.Transport.SourceSlices
import OriginalSeedRecoder.Transport.ZeroIndProof

/-! Induction on every numerical instance, at the fixed input width. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


def part26 : Slice where
  glue := joint (fun _ _ _ h _ _ v _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (indPack v (View.interp (View.enter e Z) h)))

theorem step26 (M : Type) [Ops M] [Model M] : Step M 26 part26 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,bound,ok,en,_,_,_,suc⟩ := ready
  obtain ⟨_,r⟩ := (Checker.rule26 c h p q _).mp (pos good.2).symm
  rw [restrictR r] at suc
  rw [costEq (scan26 h p q),descHeight] at bound
  rw [Done,emit26]
  simp only [part26,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  exact inductionT ok en (leTrans (leAddLeft _ (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leSucc (leZ _))))))))))) bound)

#print axioms step26
end Aperture.PRA.Finite.Expr.Plain
