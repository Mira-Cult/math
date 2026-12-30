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

/-! Implication-right uses the stability program read from the *child*
    sequent. The matching lemma aligns that scan with the checked formula. -/
def impRequest (v d e D g n a b x y : M) :=
  addR v d (wkScope e) (consN O D) (PA.plus g (interp e x)) n (consN (width g) a) b y
def impPacket (v e g x y u : M) :=
  lamAt (interp e x)
    (appAt (stabCert v (PA.plus g (interp e x)) (wkScope e) y) (childR (wkScope e) y u))
@[omega_quote] theorem qImpRequest (v d e D g n a b x y : PR 1) (z : M) :
    at1 (impRequest v d e D g n a b x y) z =
      impRequest (at1 v z) (at1 d z) (at1 e z) (at1 D z) (at1 g z)
        (at1 n z) (at1 a z) (at1 b z) (at1 x z) (at1 y z) := by
  simp only [impRequest,omega_quote]
declare_model_quote qimpPacket for impPacket [a, b, c, d, e, f] at z

def part13 : Slice where
  fst := inherited (fun c _ p _ v d e D g n a b =>
    impRequest v d e D g n a (tail b) (head (L (infer c p))) (head (R (infer c p))))
  glue := joint (fun u _ c _ p _ v _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (impPacket v e g (head (L (infer c p))) (head (R (infer c p))) u))

theorem step13 (M : Type) [Ops M] [Model M] : Step M 13 part13 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,nr,nl,r⟩ := (Checker.rule13 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=13) (by decide) good
  rw [costEq (scan13 h p q),sideL p' nl,sideR p' nr,descHeight,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  obtain ⟨pm,qm⟩ := splitCost m
  have la : at1 part13.fst (premise 13 c h p q (requestN v d e D g n a b)) =
      impRequest v d e D g n a (tail b) (head (L (infer c p))) (head (R (infer c p))) := by
    simp only [part13,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,R,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  have top := suc.topR
  rw [viewImp] at top
  have xp := interpGood en (head (L (infer c p)))
  have xq := interpGood en (head (R (infer c p)))
  have ok' : Clean (PA.plus g (interp e (head (L (infer c p))))) := ok.next xp.weaker
  have child := runR (c:=c) (e:=wkScope e) l ctx k o ok' (normalScope ..)
    (tok.nextToken _) (num.step _) (ant.bindL _) (suc.tail.step _)
    (cons_decode nl).symm (cons_decode nr).symm (portRoom qm)
  rw [widthPlus] at child
  have liftY := interpGood (normalScope (raising Z O) e) (head (R (infer c p)))
  have y := stableT (v:=v) (D:=consN O D) ok' (normalScope (raising Z O) e)
    (leTrans (leAddLeft _ (Exec.ltLit (show 5 < 16 by decide))) qm)
  have result := y.app child liftY.double.1 liftY.1
  have hgt : height (arr (interp e (head (L (infer c p)))) (interp e (head (R (infer c p))))) ≤ₚ d := by
    rw [hArr xp.validity xq.validity,hInterp,hInterp]
    exact leTrans (leStep _) (by simpa only [lit,addS,addZ] using portRoom m)
  have ar := Proves.lam (a:=interp e (head (L (infer c p)))) (b:=interp e (head (R (infer c p))))
    (by rw [wkInterp e (head (R (infer c p)))];exact result) ok.1 xp.validity xq.validity hgt
  have label := sideR p' nr
  unfold post at label
  rw [Done,emit13,label]
  simp only [part13,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,R,fstPair,sndPair]
  exact Proves.app top.get ar (xp.arr xq).1 botGood.1

#print axioms step13
end Aperture.PRA.Finite.Expr.Plain
