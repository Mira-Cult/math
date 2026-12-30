import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceQuantApply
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

/-! The two explicit witness rules call the same specialization
routine. In exists-right the specialization occurs under a lambda;
both the old numeric witnesses and the family shift. -/
namespace Quantifier

def negFamily (s e a : M) := quant s (neg (interp (enter e s) a))
theorem wkFamily (s e a : M) : wk (negFamily s e a) = negFamily s (wkScope e) a := by
  rw [negFamily,←View.chRaise,View.chQuant,View.chNeg,View.chInterp,View.chEnter]
  rfl
declare_model_quote qNegFam for negFamily [s, e, a]

def instanceAt (h : M) := substM (F h) Z (G (G h)) (F (G h))
def blocker (e h : M) := negFamily (F h) e (F (G h))
declare_model_quote qInstanceAt for instanceAt [h]
declare_model_quote qBlocker for blocker [e, h]
end Quantifier

def part20 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b =>
    addL v d e D g n (tail a) b (instanceAt h))
  glue := joint (fun u _ _ h _ _ v _ e _ g n a _ =>
    appAt (childL e (instanceAt h) u)
      (applyPack Z v e g n (F h) (F (G h)) (G (G h)) (fetchAt g (head a))))

def part22 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b =>
    addR v d (wkScope e) (consN O D) (PA.plus g (blocker e h)) n a (tail b) (instanceAt h))
  glue := joint (fun u _ _ h _ _ v _ e _ g n _ b =>
    appAt (fetchAt g (head b))
      (lamAt (blocker e h) (appAt (childR (wkScope e) (instanceAt h) u)
        (applyPack O v (wkScope e) (PA.plus g (blocker e h)) n (F h) (F (G h)) (G (G h))
          (PA.last (wk (blocker e h)))))))

theorem step20via (M : Type) [Ops M] [Model M] (sp : Seals M) : Step M 20 part20 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good ih _ ready
  obtain ⟨cx,k,bound,ok,en,tok,nums,ant,suc⟩ := ready
  obtain ⟨⟨⟨hs,wf⟩,hx⟩,_,nz,bhd,r⟩ := (Checker.rule20 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan20 h p q)] at bound
  have room := Quantifier.room bound
  have z := ih (by decide)
  simp only [part20,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair] at z
  change Job c _ _ _ at z
  have j := runL z cx k room.cost ok en tok nums ant.tail suc
    (by rw [instanceAt,←bhd,cons_decode nz]) rfl (room.afterSub _)
  have x := ant.topL
  rw [allTy,←portL (enter _ _) _] at x
  have can := payload (h:=h) ((Checker.shape (by decide) (by decide) h p q).mp good.1).1
  have use := applyChecked (f:=Z) (v:=v) sp ok en room nums k hs wf hx can x.get
  rw [portL,Quantifier.wires,condZ] at use
  rw [Done,emit20]
  simp only [part20,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  exact j.app use (interpGood en _).1 botGood.1

theorem step22via (M : Type) [Ops M] [Model M] (sp : Seals M) : Step M 22 part22 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good ih _ ready
  obtain ⟨cx,k,bound,ok,en,tok,nums,ant,suc⟩ := ready
  obtain ⟨⟨⟨hs,wf⟩,hx⟩,_,nz,bhd,r⟩ := (Checker.rule22 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan22 h p q)] at bound
  have room := Quantifier.room bound
  have z := ih (by decide)
  simp only [part22,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair] at z
  change Job c _ _ _ at z
  have lab := interpGood (View.normalEnter e (F h)) (F (G h))
  have fam : Good (blocker e h) := lab.neg.quant _
  have ok' := ok.next fam.weaker
  have en' : View.Normal (wkScope e) := View.normalScope ..
  have j := runR z cx k room.cost ok' en' (tok.nextToken _) (nums.step _)
    (ant.step _) (suc.tail.step _) rfl (by rw [instanceAt,←bhd,cons_decode nz]) (room.afterSub _)
  rw [widthPlus] at j
  have can := payload (h:=h) ((Checker.shape (by decide) (by decide) h p q).mp good.1).1
  have binderValue : Proves nativeB v d (consN O D) (PA.plus g (blocker e h))
      (PA.last (wk (blocker e h))) (varN Z) (quant (F h) (port O (enter (wkScope e) (F h)) (F (G h)))) := by
    rw [portR,←show wk (blocker e h) = quant (F h) (neg (interp (enter (wkScope e) (F h)) (F (G h))))
       from wkFamily ..]
    exact PA.newest _ _
  have use := applyChecked (f:=O) sp ok' en' room (nums.step _) k hs wf hx can binderValue
  rw [portR,widthCons,weakLength,Quantifier.wires,show (O:M) = S Z from rfl,condS] at use
  have t := j.app use (interpGood en' _).neg.1 botGood.1
  have x := suc.topR
  rw [exTy] at x
  rw [Done,emit22]
  simp only [part22,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine x.get.app (PA.abstractNeg t ok.1 fam.validity ?_) fam.neg.1 botGood.1
  rw [hNeg fam.validity,blocker,negFamily,hQuant,hNeg lab.validity,hInterp]
  exact leTrans (leSucc (qSucc ..)) room.further

#print axioms step20via
#print axioms step22via
end Aperture.PRA.Finite.Expr.Plain
