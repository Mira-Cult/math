import OriginalSeedRecoder.Transport.ModelQuotePlan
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

/-! Implication-left passes the current antecedent to the old function
    one scope later, then returns its result through the right subproof. -/
def pushImp (g x i : M) := appAt (fetchAt (PA.plus g x) i) (last (wk x))
def elimPacket (g e i x y u w : M) :=
  appAt (childR e x u) (lamAt (interp e x)
    (appAt (childL (wkScope e) y w) (pushImp g (interp e x) i)))
declare_model_quote qpushImp for pushImp [a, b, c] at z
declare_model_quote qelimPacket for elimPacket [a, b, c, d, e, f, g] at z

theorem pushImpT (z : Var g h (arr x y)) :
    Proves nativeB v d (consN O D) (PA.plus g x) (pushImp g x h)
      (feedN (useN (S (width g)) h) (varN Z)) (wk y) := by
  have t := z.next (wk x)
  rw [wkArr] at t
  rw [←widthPlus g x]
  exact Proves.app t.get (newest ..) (machine.normalShift ..) (machine.normalShift ..)

def part12 : Slice where
  fst := inherited (fun c _ p _ v d e D g n a b => addR v d e D g n (tail a) b (head (R (infer c p))))
  snd := inherited (fun c _ p q v d e D g n a b =>
    addL v d (wkScope e) (consN O D) (PA.plus g (interp e (head (R (infer c p)))))
      n (tail a) b (head (L (infer c q))))
  glue := joint (fun u w c _ p q _ _ e _ g _ a _ =>
    elimPacket g e (head a) (head (R (infer c p))) (head (L (infer c q))) u w)

theorem step12 (M : Type) [Ops M] [Model M] : Step M 12 part12 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left right ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,nr,nl,vx,vy,r⟩ := (Checker.rule12 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=12) (by decide) good
  have q' := Checker.rightGood (t:=12) (by decide) good
  rw [costEq (scan12 h p q),sideR p' nr,sideL q' nl,descHeight,descHeight] at bound
  obtain ⟨fm,pq⟩ := splitCost bound
  obtain ⟨pM,qM⟩ := splitCost fm
  obtain ⟨pK,qK⟩ := splitCost pq
  have la : at1 part12.fst (premise 12 c h p q (requestN v d e D g n a b)) =
      addR v d e D g n (tail a) b (head (R (infer c p))) := by
    simp only [part12,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,R,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have ra : at1 part12.snd (premise 12 c h p q (requestN v d e D g n a b)) =
      addL v d (wkScope e) (consN O D) (PA.plus g (interp e (head (R (infer c p)))))
      n (tail a) b (head (L (infer c q))) := by
    simp only [part12,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,R,fstPair,sndPair]
  have j := right (by decide)
  rw [ra] at j
  have top := ant.topL
  rw [viewImp] at top
  have xp := interpGood en (head (R (infer c p)))
  have xq := interpGood en (head (L (infer c q)))
  have lp := runR (c:=c) l ctx k pK ok en tok num ant.tail suc
    vx (cons_decode nr).symm (portRoom pM)
  have ok' : Clean (PA.plus g (interp e (head (R (infer c p))))) := ok.next xp.weaker
  have lq := runL j ctx k qK ok' (normalScope ..)
    (tok.nextToken _) (num.step _) (ant.tail.step _) (suc.step _)
    (cons_decode nl).symm vy.symm (portRoom qM)
  rw [widthPlus,←wkInterp] at lq
  have body := lq.app (pushImpT top) xq.weaker.1 botGood.1
  have hx : height (neg (interp e (head (R (infer c p))))) ≤ₚ d := by
    rw [hNeg xp.validity];exact leTrans (leStep _) (roomX e pM)
  have lam := abstractNeg body ok.1 xp.validity hx
  rw [Done,emit12]
  simp only [part12,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,R,fstPair,sndPair]
  exact lp.app lam xp.neg.1 botGood.1

#print axioms step12
end Aperture.PRA.Finite.Expr.Plain
