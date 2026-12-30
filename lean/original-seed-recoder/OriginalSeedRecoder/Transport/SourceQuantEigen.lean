import OriginalSeedRecoder.Transport.SourceQuantBind
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

open View (interp depth neg qH hNeg hInterp hQuant wkInterp wkNeg)
open Checker (hasM substM pushM L R infer wfM)
variable {s l h : M}
open Quantifier

/-! Forall-right and exists-left use the arithmetic binder at sort zero
and a fresh predicative name at positive sorts. The printer, not the
certificate, fixes whether the new port contributes a term variable. -/

def part21 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b =>
    addR v d (enter e (F h)) (ghostB (F h) D) (ctxB (F h) g) (newNN (F h) (width g) n)
      a (tail b) (F (G h)))
  glue := joint (fun u _ _ h _ _ v _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (takeBind (F h)
      (appAt (stabCert v (ctxB (F h) g) (enter e (F h)) (F (G h)))
        (childR (enter e (F h)) (F (G h)) u))))

def part23 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b =>
    addL v d (enter e (F h)) (ghostB (F h) D) (ctxB (F h) g) (newNN (F h) (width g) n)
      (tail a) b (F (G h)))
  glue := joint (fun u _ _ h _ _ _ _ e _ g _ a _ =>
    appAt (fetchAt g (head a)) (takeBind (F h) (childL (enter e (F h)) (F (G h)) u)))

theorem step21 (M : Type) [Ops M] [Model M] : Step M 21 part21 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good ih _ ready
  obtain ⟨cx,k,bound,ok,_,tok,nums,ant,suc⟩ := ready
  obtain ⟨⟨⟨hs,_⟩,hl,hr⟩,child,r⟩ := (Checker.rule21 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan21 h p q)] at bound
  have room := Quantifier.room bound
  have z := ih (by decide)
  simp only [part21,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair] at z
  change Job (pushM c (F h)) _ _ _ at z
  have en := View.normalEnter e (F h)
  have gOk := ok.enterB (F h)
  have j := runR z (Checker.ctxOK cx _) ((Checker.ctxWidth ..).trans k)
    room.cost gOk en (tok.enterToken _) (nums.enterB cx _ hs)
    (ant.enter _ hl) (suc.tail.enter _ hr)
    (by rw [child,L,Checker.output,predS,fstPair]) (by rw [child,R,Checker.output,predS,sndPair])
    (room.pay (by decide))
  rw [ctxBWidth] at j
  have t := interpGood en (F (G h))
  have m := (stableT (v:=v) (D:=ghostB (F h) D) gOk en (room.pay (by decide))).app
    j t.double.1 t.1
  have x := suc.topR
  rw [allTy] at x
  rw [Done,emit21]
  simp only [part21,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine x.get.app (takeT ok t.validity ?_ m) (t.quant _).1 botGood.1
  rw [hInterp];exact room.simple

theorem step23 (M : Type) [Ops M] [Model M] : Step M 23 part23 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good ih _ ready
  obtain ⟨cx,k,bound,ok,_,tok,nums,ant,suc⟩ := ready
  obtain ⟨⟨⟨hs,_⟩,hl,hr⟩,child,r⟩ := (Checker.rule23 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan23 h p q)] at bound
  have room := Quantifier.room bound
  have z := ih (by decide)
  simp only [part23,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair] at z
  change Job (pushM c (F h)) _ _ _ at z
  have en := View.normalEnter e (F h)
  have j := runL z (Checker.ctxOK cx _) ((Checker.ctxWidth ..).trans k)
    room.cost (ok.enterB _) en (tok.enterToken _) (nums.enterB cx _ hs)
    (ant.tail.enter _ hl) (suc.enter _ hr)
    (by rw [child,L,Checker.output,predS,fstPair]) (by rw [child,R,Checker.output,predS,sndPair])
    (room.pay (by decide))
  rw [ctxBWidth] at j
  have t := interpGood en (F (G h))
  have x := ant.topL
  rw [exTy] at x
  rw [Done,emit23]
  simp only [part23,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine x.get.app (takeT ok t.neg.validity ?_ j) (t.neg.quant _).1 botGood.1
  rw [hNeg t.validity,hInterp];exact room.negated

#print axioms step21
#print axioms step23
end Aperture.PRA.Finite.Expr.Plain
