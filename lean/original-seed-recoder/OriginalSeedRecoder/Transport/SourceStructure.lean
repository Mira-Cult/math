import OriginalSeedRecoder.Transport.PortFocus
import OriginalSeedRecoder.Transport.SourceSlices

/-! The six structural cases alter only the inherited ports. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


def part3 : Slice where
  fst := inherited (fun _ _ _ _ v d e D g n a b => requestN v d e D g n (tail a) b)
  glue := F (G sym)

theorem step3 (M : Type) [Ops M] [Model M] : Step M 3 part3 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,r⟩ := (Checker.rule3 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan3 h p q)] at bound
  have l := left (by decide)
  have act : at1 part3.fst (premise 3 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n (tail a) b := by
    simp only [part3,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit3]
  simp only [part3,omega_quote,fstPair,sndPair]
  exact l ⟨ctx,k,bound,ok,en,tok,num,ant.tail,suc⟩

def part4 : Slice where
  fst := inherited (fun _ _ _ _ v d e D g n a b => requestN v d e D g n a (tail b))
  glue := F (G sym)

theorem step4 (M : Type) [Ops M] [Model M] : Step M 4 part4 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,r⟩ := (Checker.rule4 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan4 h p q)] at bound
  have l := left (by decide)
  have act : at1 part4.fst (premise 4 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n a (tail b) := by
    simp only [part4,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit4]
  simp only [part4,omega_quote,fstPair,sndPair]
  exact l ⟨ctx,k,bound,ok,en,tok,num,ant,suc.tail⟩

def part5 : Slice where
  fst := inherited (fun _ _ _ _ v d e D g n a b => requestN v d e D g n (consN (head a) a) b)
  glue := F (G sym)

theorem step5 (M : Type) [Ops M] [Model M] : Step M 5 part5 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,ne,nz,eql,r⟩ := (Checker.rule5 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan5 h p q)] at bound
  have l := left (by decide)
  have act : at1 part5.fst (premise 5 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n (consN (head a) a) b := by
    simp only [part5,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit5]
  simp only [part5,omega_quote,fstPair,sndPair]
  rw [←cons_decode nz] at ant
  have restored := ant.contract
  rw [cons_decode nz,←eql,cons_decode ne] at restored
  exact l ⟨ctx,k,bound,ok,en,tok,num,restored,suc⟩

def part6 : Slice where
  fst := inherited (fun _ _ _ _ v d e D g n a b => requestN v d e D g n a (consN (head b) b))
  glue := F (G sym)

theorem step6 (M : Type) [Ops M] [Model M] : Step M 6 part6 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,ne,nz,eql,r⟩ := (Checker.rule6 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan6 h p q)] at bound
  have l := left (by decide)
  have act : at1 part6.fst (premise 6 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n a (consN (head b) b) := by
    simp only [part6,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit6]
  simp only [part6,omega_quote,fstPair,sndPair]
  rw [←cons_decode nz] at suc
  have restored := suc.contract
  rw [cons_decode nz,←eql,cons_decode ne] at restored
  exact l ⟨ctx,k,bound,ok,en,tok,num,ant,restored⟩

def part7 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b => requestN v d e D g n (picked h a) b)
  glue := F (G sym)

theorem step7 (M : Type) [Ops M] [Model M] : Step M 7 part7 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,ne,lim,r⟩ := (Checker.rule7 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan7 h p q)] at bound
  have l := left (by decide)
  have act : at1 part7.fst (premise 7 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n (picked h a) b := by
    simp only [part7,inherited,readReq,premise,taskN,nodeN,requestN,picked,Checker.updateM,result,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit7]
  simp only [part7,omega_quote,fstPair,sndPair]
  exact l ⟨ctx,k,bound,ok,en,tok,num,ant.exchange ne lim,suc⟩

def part8 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b => requestN v d e D g n a (picked h b))
  glue := F (G sym)

theorem step8 (M : Type) [Ops M] [Model M] : Step M 8 part8 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,ne,lim,r⟩ := (Checker.rule8 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan8 h p q)] at bound
  have l := left (by decide)
  have act : at1 part8.fst (premise 8 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n a (picked h b) := by
    simp only [part8,inherited,readReq,premise,taskN,nodeN,requestN,picked,Checker.updateM,result,omega_quote,fstPair,sndPair]
  rw [act,jobEq] at l
  rw [Done,emit8]
  simp only [part8,omega_quote,fstPair,sndPair]
  exact l ⟨ctx,k,bound,ok,en,tok,num,ant,suc.exchange ne lim⟩


#print axioms step3
#print axioms step6
#print axioms step8
end Aperture.PRA.Finite.Expr.Plain
