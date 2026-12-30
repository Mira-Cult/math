import OriginalSeedRecoder.Transport.SourceConnectPair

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

def part14 : Slice where
  fst := inherited (fun c h p _ v d e D g n a b =>
    twin v d e D g n (consN (width g) (tail a)) b
      (interp e (head (L (infer c p)))) (interp e h))
  glue := joint (fun u _ c h p _ _ _ e _ g _ a _ =>
    appAt (fetchAt g (head a)) (twinAt (interp e (head (L (infer c p)))) (interp e h) u))

theorem step14 (M : Type) [Ops M] [Model M] : Step M 14 part14 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,ne,r⟩ := (Checker.rule14 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=14) (by decide) good
  rw [costEq (scan14 h p q),sideL p' ne,descHeight,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  obtain ⟨j,k'⟩ := splitCost m
  have la : at1 part14.fst (premise 14 c h p q (requestN v d e D g n a b)) =
      twin v d e D g n (consN (width g) (tail a)) b
      (interp e (head (L (infer c p)))) (interp e h) := by
    simp only [part14,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have top := ant.topL
  rw [viewConj] at top
  have selected := (ant.tail.bindL (head (L (infer c p)))).step (wk (wk (interp e h)))
  rw [cons_decode ne] at selected
  have child := twinT (c:=c) l ctx k o ok tok num
    selected ((suc.step _).step _)
    (interpGood en (head (L (infer c p)))) (interpGood en h)
    (roomX _ j) (roomX _ k')
  rw [Done,emit14]
  simp only [part14,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  exact Proves.app top.get child ((interpGood en (head (L (infer c p)))).arr (interpGood en h).neg).1 botGood.1


def part15 : Slice where
  fst := inherited (fun c h p _ v d e D g n a b =>
    twin v d e D g n (consN (S (width g)) (tail a)) b
      (interp e h) (interp e (head (L (infer c p)))))
  glue := joint (fun u _ c h p _ _ _ e _ g _ a _ =>
    appAt (fetchAt g (head a)) (twinAt (interp e h) (interp e (head (L (infer c p)))) u))

theorem step15 (M : Type) [Ops M] [Model M] : Step M 15 part15 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,ne,r⟩ := (Checker.rule15 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=15) (by decide) good
  rw [costEq (scan15 h p q),sideL p' ne,descHeight,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  obtain ⟨j,k'⟩ := splitCost m
  have la : at1 part15.fst (premise 15 c h p q (requestN v d e D g n a b)) =
      twin v d e D g n (consN (S (width g)) (tail a)) b
      (interp e h) (interp e (head (L (infer c p)))) := by
    simp only [part15,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have top := ant.topL
  rw [viewConj] at top
  have selected := (ant.tail.step (wk (interp e h))).bindL (head (L (infer c p)))
  rw [widthCons,weakLength,←wkInterp] at selected
  rw [cons_decode ne] at selected
  have child := twinT (c:=c) l ctx k o ok tok num
    selected ((suc.step _).step _)
    (interpGood en h) (interpGood en (head (L (infer c p))))
    (roomX _ k') (roomX _ j)
  rw [Done,emit15]
  simp only [part15,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  exact Proves.app top.get child ((interpGood en h).arr (interpGood en (head (L (infer c p)))).neg).1 botGood.1


def part18 : Slice where
  fst := inherited (fun c h p _ v d e D g n a b =>
    twin v d e D g n a (consN (width g) (tail b))
      (View.neg (interp e (head (R (infer c p))))) (View.neg (interp e h)))
  glue := joint (fun u _ c h p _ _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (twinAt (View.neg (interp e (head (R (infer c p))))) (View.neg (interp e h)) u))

theorem step18 (M : Type) [Ops M] [Model M] : Step M 18 part18 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,ne,r⟩ := (Checker.rule18 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=18) (by decide) good
  rw [costEq (scan18 h p q),sideR p' ne,descHeight,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  obtain ⟨j,k'⟩ := splitCost m
  have la : at1 part18.fst (premise 18 c h p q (requestN v d e D g n a b)) =
      twin v d e D g n a (consN (width g) (tail b))
      (View.neg (interp e (head (R (infer c p))))) (View.neg (interp e h)) := by
    simp only [part18,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have top := suc.topR
  rw [viewDisj] at top
  have selected := (suc.tail.bindR (head (R (infer c p)))).step (wk (wk (View.neg (interp e h))))
  rw [cons_decode ne] at selected
  have child := twinT (c:=c) l ctx k o ok tok num
    ((ant.step _).step _) selected
    (interpGood en (head (R (infer c p)))).neg (interpGood en h).neg
    (roomNeg _ j) (roomNeg _ k')
  rw [Done,emit18]
  simp only [part18,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  exact Proves.app top.get child ((interpGood en (head (R (infer c p)))).neg.arr (interpGood en h).neg.neg).1 botGood.1


def part19 : Slice where
  fst := inherited (fun c h p _ v d e D g n a b =>
    twin v d e D g n a (consN (S (width g)) (tail b))
      (View.neg (interp e h)) (View.neg (interp e (head (R (infer c p))))))
  glue := joint (fun u _ c h p _ _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (twinAt (View.neg (interp e h)) (View.neg (interp e (head (R (infer c p))))) u))

theorem step19 (M : Type) [Ops M] [Model M] : Step M 19 part19 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,ne,r⟩ := (Checker.rule19 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=19) (by decide) good
  rw [costEq (scan19 h p q),sideR p' ne,descHeight,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  obtain ⟨j,k'⟩ := splitCost m
  have la : at1 part19.fst (premise 19 c h p q (requestN v d e D g n a b)) =
      twin v d e D g n a (consN (S (width g)) (tail b))
      (View.neg (interp e h)) (View.neg (interp e (head (R (infer c p))))) := by
    simp only [part19,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have top := suc.topR
  rw [viewDisj] at top
  have selected := (suc.tail.step (wk (View.neg (interp e h)))).bindR (head (R (infer c p)))
  rw [widthCons,weakLength,←wkInterp,←wkNeg] at selected
  rw [cons_decode ne] at selected
  have child := twinT (c:=c) l ctx k o ok tok num
    ((ant.step _).step _) selected
    (interpGood en h).neg (interpGood en (head (R (infer c p)))).neg
    (roomNeg _ k') (roomNeg _ j)
  rw [Done,emit19]
  simp only [part19,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  exact Proves.app top.get child ((interpGood en h).neg.arr (interpGood en (head (R (infer c p)))).neg.neg).1 botGood.1

#print axioms step14
#print axioms step15
#print axioms step18
#print axioms step19
end Aperture.PRA.Finite.Expr.Plain
