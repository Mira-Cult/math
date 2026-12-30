import OriginalSeedRecoder.Transport.SourceConnectBind
import OriginalSeedRecoder.Transport.SourceStable
import OriginalSeedRecoder.Transport.PortViews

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

theorem sideL (ok : Checker.Good c p) (h : L (infer c p) ≠ Z) :
    head (prior p) = descN (head (L (infer c p))) := by
  rw [(matchScan ok).1,headMap h]

theorem sideR (ok : Checker.Good c p) (h : R (infer c p) ≠ Z) :
    head (post p) = descN (head (R (infer c p))) := by
  rw [(matchScan ok).2,headMap h]

theorem splitCost (h : supN x y ⊕ₚ lit 16 ≤ₚ d) :
    x ⊕ₚ lit 16 ≤ₚ d ∧ y ⊕ₚ lit 16 ≤ₚ d :=
  ⟨leTrans (leAddRight (supLe.mp (leR _)).1 _) h,
   leTrans (leAddRight (supLe.mp (leR _)).2 _) h⟩

theorem portRoom (h : x ⊕ₚ lit 16 ≤ₚ d) : x ⊕ₚ lit 2 ≤ₚ d :=
  leTrans (leAddLeft x (Exec.ltLit (show 1 < 16 by decide))) h

theorem viewDisj (e a b : M) : interp e (bin 6 a b) = disj (interp e a) (interp e b) := by
  rw [bin,View.interpPair (Exec.ltLit (show 3 < 6 by decide)) (Exec.ltLit (show 6 < 7 by decide)),
    fstPair,sndPair,View.connective,eqvMiss _ _ (ltNe (Exec.ltLit (show 4 < 6 by decide))).symm,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 5 < 6 by decide))).symm]

def part10 : Slice where
  fst := inherited (fun _ _ _ _ v d e D g n a b =>
    requestN v d e D g n (tail a) (consN (head a) b))
  glue := F (G sym)

theorem step10 (M : Type) [Ops M] [Model M] : Step M 10 part10 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,nr,r⟩ := (Checker.rule10 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan10 h p q)] at bound
  have la : at1 part10.fst (premise 10 c h p q (requestN v d e D g n a b)) =
      requestN v d e D g n (tail a) (consN (head a) b) := by
    simp only [part10,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  rw [Done,emit10]
  simp only [part10,omega_quote,fstPair,sndPair]
  rw [jobEq] at l
  refine l ⟨ctx,k,bound,ok,en,tok,num,ant.tail,?_⟩
  have top := ant.topL
  rw [interpNeg] at top
  have b' := Ports.cons (f:=O) (a:=head (R (infer c p))) (i:=head a) (by
      rw [port,O,condS];exact top) suc
  rw [cons_decode nr] at b'
  exact b'

def part11 : Slice where
  fst := inherited (fun c _ p _ v d e D g n a b =>
    addL v d e D g n a (tail b) (head (L (infer c p))))
  glue := joint (fun u _ c _ p _ _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (childL e (head (L (infer c p))) u))

theorem step11 (M : Type) [Ops M] [Model M] : Step M 11 part11 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left _ ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,nl,r⟩ := (Checker.rule11 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  have p' : Checker.Good c p := Checker.leftGood (t:=11) (by decide) good
  rw [costEq (scan11 h p q),sideL p' nl,descHeight] at bound
  obtain ⟨m,o⟩ := splitCost bound
  have la : at1 part11.fst (premise 11 c h p q (requestN v d e D g n a b)) =
      addL v d e D g n a (tail b) (head (L (infer c p))) := by
    simp only [part11,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have l := left (by decide)
  rw [la] at l
  rw [Done,emit11]
  simp only [part11,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,L,fstPair,sndPair]
  have top := suc.topR
  rw [interpNeg] at top
  have child := runL (c:=c) l ctx k o ok en tok num ant suc.tail (cons_decode nl).symm rfl (portRoom m)
  exact Proves.app top.get child (interpGood en _).neg.1 botGood.1

#print axioms step10
#print axioms step11
end Aperture.PRA.Finite.Expr.Plain
