import OriginalSeedRecoder.Transport.SourceConnectNeg

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t c xs ys n : M}


open Checker (infer L R bin)
open Pairing (viewImp viewConj)

def part17 : Slice where
  fst := inherited (fun c _ p _ v d e D g n a b => addL v d e D g n (tail a) b (head (L (infer c p))))
  snd := inherited (fun c _ _ q v d e D g n a b => addL v d e D g n (tail a) b (head (L (infer c q))))
  glue := joint (fun u w c _ p q _ _ e _ g _ a _ =>
    appAt (appAt (fetchAt g (head a)) (childL e (head (L (infer c p))) u))
      (childL e (head (L (infer c q))) w))

theorem step17 (M : Type) [Ops M] [Model M] : Step M 17 part17 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left right ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,nl,nr,vx,vy,r⟩ := (Checker.rule17 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=17) (by decide) good
  have q' := Checker.rightGood (t:=17) (by decide) good
  rw [costEq (scan17 h p q),sideL p' nl,sideL q' nr,descHeight,descHeight] at bound
  obtain ⟨fm,pq⟩ := splitCost bound
  obtain ⟨pM,qM⟩ := splitCost fm
  obtain ⟨pK,qK⟩ := splitCost pq
  have la : at1 part17.fst (premise 17 c h p q (requestN v d e D g n a b)) =
      addL v d e D g n (tail a) b (head (L (infer c p))) := by
    simp only [part17,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have ra : at1 part17.snd (premise 17 c h p q (requestN v d e D g n a b)) =
      addL v d e D g n (tail a) b (head (L (infer c q))) := by
    simp only [part17,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have j := right (by decide)
  rw [ra] at j

  have lp := runL (c:=c) l ctx k pK ok en tok num ant.tail suc
    (cons_decode nl).symm rfl (portRoom pM)
  have lq := runL (c:=c) j ctx k qK ok en tok num ant.tail suc
    (by rw [vx,cons_decode nr]) vy.symm (portRoom qM)
  have top := ant.topL
  rw [viewDisj] at top
  have xp := interpGood en (head (L (infer c p)))
  have xq := interpGood en (head (L (infer c q)))
  rw [Done,emit17]
  simp only [part17,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  exact (Proves.app top.get lp xp.neg.1 xq.double.1).app lq xq.neg.1 botGood.1

#print axioms step17
end Aperture.PRA.Finite.Expr.Plain
