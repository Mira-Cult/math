import OriginalSeedRecoder.Transport.SourceSlices

/-! Identity and bottom. Neither generates any recursive obligation. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

def part1 : Slice := { glue := joint (fun _ _ _ _ _ _ _ _ _ _ g _ a b =>
    appAt (fetchAt g (head b)) (fetchAt g (head a))) }

def part2 : Slice := { glue := joint (fun _ _ _ _ _ _ _ _ _ _ g _ a _ =>
    fetchAt g (head a)) }

theorem step1 (M : Type) [Ops M] [Model M] : Step M 1 part1 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,_,_,en,_,_,ant,suc⟩ := ready
  obtain ⟨_,r⟩ := (Checker.rule1 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [Done,emit1]
  simp only [part1,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  exact Proves.app suc.topR.get ant.topL.get (interpGood en h).1 botGood.1

theorem step2 (M : Type) [Ops M] [Model M] : Step M 2 part2 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,_,_,_,_,_,ant,_⟩ := ready
  have r := (Checker.rule2 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [Done,emit2]
  simp only [part2,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  have j := ant.topL
  rw [View.interpBot] at j
  exact j.get

#print axioms step1
#print axioms step2
end Aperture.PRA.Finite.Expr.Plain
