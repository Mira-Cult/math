import OriginalSeedRecoder.Transport.SourceSlices
import OriginalSeedRecoder.Transport.SourcePA
import OriginalSeedRecoder.Transport.PortViews

/-! Explicit local certificates for extensionality and the PA menu. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


def part25 : Slice where
  glue := joint (fun _ _ _ h _ _ _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (extCert g e h))

theorem step25 (M : Type) [Ops M] [Model M] : Step M 25 part25 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,bound,ok,en,_,_,_,suc⟩ := ready
  obtain ⟨_,r⟩ := (Checker.rule25 c h p q _).mp (pos good.2).symm
  rw [restrictR r] at suc
  rw [costEq (scan25 h p q)] at bound
  rw [Done,emit25]
  simp only [part25,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  exact extT ok e h (leTrans (leAddLeft _ (leSucc (leSucc (leSucc (leZ _))))) bound)


def part29 : Slice where
  glue := joint (fun _ _ _ h _ _ _ _ _ _ g _ _ b =>
    appAt (fetchAt g (head b)) (paCert g h))

theorem step29 (M : Type) [Ops M] [Model M] : Step M 29 part29 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,bound,ok,en,tok,_,_,suc⟩ := ready
  obtain ⟨_,r⟩ := (Checker.rule29 c h p q _).mp (pos good.2).symm
  rw [restrictR r] at suc
  rw [costEq (scan29 h p q),addZero] at bound
  rw [Done,emit29]
  simp only [part29,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  exact pa ok bound tok ((Checker.shape (t:=29) (by decide) (by decide) h p q).mp good.1).1

#print axioms step25
#print axioms step29
end Aperture.PRA.Finite.Expr.Plain
