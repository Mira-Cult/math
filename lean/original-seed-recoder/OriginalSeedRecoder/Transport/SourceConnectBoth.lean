import OriginalSeedRecoder.Transport.SourceConnectJoin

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

def part16 : Slice where
  fst := inherited (fun c _ p q v d e D g n a b =>
    addR v d (wkScope e) (consN O D) (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) n a (tail b) (head (R (infer c p))))
  snd := inherited (fun c _ p q v d e D g n a b =>
    addR v d (wkScope (wkScope e)) (consN O (consN O D))
      (PA.plus (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) (wk (interp e (head (R (infer c p)))))) n a (tail b) (head (R (infer c q))))
  glue := joint (fun u w c _ p q _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b))
      (Join.make (interp e (head (R (infer c p)))) (interp e (head (R (infer c q))))
        (childR (wkScope e) (head (R (infer c p))) u)
        (childR (wkScope (wkScope e)) (head (R (infer c q))) w)))

theorem step16 (M : Type) [Ops M] [Model M] : Step M 16 part16 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left right ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,nl,nr,vx,vy,r⟩ := (Checker.rule16 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=16) (by decide) good
  have q' := Checker.rightGood (t:=16) (by decide) good
  rw [costEq (scan16 h p q),sideR p' nl,sideR q' nr,descHeight,descHeight] at bound
  obtain ⟨fm,pq⟩ := splitCost bound
  obtain ⟨pM,qM⟩ := splitCost fm
  obtain ⟨pK,qK⟩ := splitCost pq
  have la : at1 part16.fst (premise 16 c h p q (requestN v d e D g n a b)) =
      addR v d (wkScope e) (consN O D) (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) n a (tail b) (head (R (infer c p))) := by
    simp only [part16,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have ra : at1 part16.snd (premise 16 c h p q (requestN v d e D g n a b)) =
      addR v d (wkScope (wkScope e)) (consN O (consN O D))
      (PA.plus (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) (wk (interp e (head (R (infer c p)))))) n a (tail b) (head (R (infer c q))) := by
    simp only [part16,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  have j := right (by decide)
  rw [ra] at j
  have xp := interpGood en (head (R (infer c p)))
  have xq := interpGood en (head (R (infer c q)))
  have cap : Clean (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) := ok.next (xp.arr xq.neg).weaker
  have cap' : Clean (PA.plus (PA.plus g (Join.selectFn (interp e (head (R (infer c p)))) (interp e (head (R (infer c q)))))) (wk (interp e (head (R (infer c p)))))) :=
    cap.next xp.weaker.weaker
  have lp := runR (c:=c) l ctx k pK cap (normalScope ..) (tok.nextToken _) (num.step _)
    (ant.step _) (suc.tail.step _) rfl (cons_decode nl).symm (portRoom pM)
  have lq := runR j ctx k qK cap' (normalScope ..) ((tok.nextToken _).nextToken _)
    ((num.step _).step _) ((ant.step _).step _) ((suc.tail.step _).step _)
    vx.symm (by rw [vy,cons_decode nr]) (portRoom qM)
  rw [widthPlus] at lp
  rw [widthPlus,widthPlus] at lq
  have body := Join.makeT ok xp xq (Join.depthRoom e pM) (Join.depthRoom e qM)
    (by rw [wkInterp e (head (R (infer c p)))];exact lp)
    (by rw [wkInterp e (head (R (infer c q))),wkInterp (wkScope e) (head (R (infer c q)))];exact lq)
  have top := suc.topR
  rw [viewConj] at top
  rw [Done,emit16]
  simp only [part16,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  exact Proves.app top.get body (xp.conj xq).1 botGood.1

#print axioms step16
end Aperture.PRA.Finite.Expr.Plain
