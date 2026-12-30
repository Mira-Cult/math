import OriginalSeedRecoder.Transport.OmegaOpenTerm
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

open Checker (termSub termLift underM liftM substM pushM wfM)
open Exec (ltLit small large eqvE)
open Aperture.PRA.Finite.Printer (readN readLeaf readNeg readPair readQuant closeD shiftD)
open Aperture.Graded.PrimitiveDescent.Walk (marking chosen occ incAt)

open Rows (width)
variable {e p j : M}

/-! Replay after an alias specializes the most recent port. -/
def unrollInit (v d s p e j : M) := pairN (pairN v d) (pairN (pairN s p) (pairN e j))
def unrollBind (t l : M) := unrollInit (F (F l)) (G (F l)) (F (F (G l)))
  (setP t (G (F (G l)))) (setE t (F (G (G l)))) (wk (G (G (G l))))
def unrollStep (t k : M) := pairN (pushM (F k) t) (unrollBind t (G k))

def unrollRule (a c v d s p e j : M) :=
  wfM c a ≠ Z → s ≤ₚ v → Normal e → machine.normal j →
    Span v d (markN v (S s) (countAt p s) a) (width p)
      (ageShift (S (width p)) (interp (insX p s (alias s Z j) e) a))
      (interp (insX p s j e) a)
def unrollCase (a c l : M) :=
  unrollRule a c (F (F l)) (G (F l)) (F (F (G l))) (G (F (G l))) (F (G (G l))) (G (G (G l)))
def unrollCheck (a l : M) :=
  let v := F (F l)
  let d := G (F l)
  let s := F (F (G l))
  let p := G (F (G l))
  let e := F (G (G l))
  let j := G (G (G l))
  spanN v d (markN v (S s) (countAt p s) a) (width p)
    (ageShift (S (width p)) (interp (insX p s (alias s Z j) e) a))
    (interp (insX p s j e) a)

def unrollTest : Test (M:=M) fun u => unrollCase (F u) (F (G u)) (G (G u)) :=
  (Checker.wfTest Num.arg.snd.fst Num.arg.fst).imp <|
    (show Test (M:=M) (fun u => F (F (G (G (G u)))) ≤ₚ F (F (G (G u)))) from
      ⟨BoolCode.le (F (F (G (G (G sym))))) (F (F (G (G sym)))),
        by intro u;simp only [omega_quote,BoolCode.le_iff]⟩).imp <|
    (show Test (M:=M) (fun u => Normal (F (G (G (G (G u)))))) from
      ⟨BoolCode.test (chScope (raising Z Z) (F (G (G (G (G sym)))))) (F (G (G (G (G sym))))),
        by intro u;simp only [raising,Normal,omega_quote,BoolCode.test_iff]⟩).imp <|
    (show Test (M:=M) (fun u => machine.normal (G (G (G (G (G u)))))) from
      ⟨BoolCode.test (changeAt (raising Z Z) (G (G (G (G (G sym)))))) (G (G (G (G (G sym))))),
        by intro u;simp only [raising,omega_quote,BoolCode.test_iff];exact chNormal _⟩).imp
    ⟨unrollCheck (F sym) (G (G sym)),by
      intro u;simp only [unrollCheck,omega_quote,spanIff]⟩

theorem moreS (s z : M) : more s (S z) = S (more s z) := by
  rcases casesZS s with rfl|⟨t,rfl⟩ <;> simp only [more,condZ,condS]

theorem openAll (p : M) (k : s ≤ₚ v) (w : wfM c a ≠ Z) (h : Normal e) (q : machine.normal j) :
    Span v d (markN v (S s) (countAt p s) a) (width p)
      (ageShift (S (width p)) (interp (insX p s (alias s Z j) e) a))
      (interp (insX p s j e) a) := by
  have m := byChange (fun x r => unrollCase x (F r) (G r)) unrollTest unrollStep
    ((Checker.pushTerm Num.arg.snd.fst Num.arg.fst.snd.fst).pairCode
      ⟨unrollBind (F (G (F sym))) (G (G sym)),by intro i;simp only [unrollBind,unrollInit,omega_quote]⟩)
    (by intro a r _ _ _ _
        simp only [markBot,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ,bot,ageRigid]
        exact Span.rigid _)
    (by intro t u x y r lo z f l n m
        rw [Checker.wfPairM lo z] at f
        simp only [markAtom lo z,interpLeaf lo,fstPair,sndPair,ageLeaf z]
        exact pairSpan z (openTerm l n m f.1.2 _) (openTerm l n m f.2 _))
    (by intro a r ih f l n m
        rw [Checker.wfNeg] at f
        rw [markNeg,interpNeg,interpNeg,ageNeg (mAny (Plain.interpMobile ..) _)]
        exact (ih f l n m).neg)
    (by intro t x y r lo hi b g f l n m
        rw [Checker.wfBinary lo hi] at f
        simp only [markPair lo hi,interpPair lo hi,fstPair,sndPair,
          ageConnect (mAny (Plain.interpMobile ..) _) (mAny (Plain.interpMobile ..) _)]
        exact connSpan (b f.1 l n m) (g f.2 l n m) t)
    (by intro t u x r b ih f l _ _
        rw [Checker.wfQuant b] at f
        simp only [unrollCase,unrollRule,unrollStep,unrollBind,unrollInit,fstPair,sndPair] at ih
        have r' := ih f.2 l (setENormal ..) (machine.normalShift ..)
        simp only [markQuant b,interpQuant b,fstPair,sndPair,
          enterXIns,wkAlias,ageBinder (mAny (Plain.interpMobile ..) _)]
        rw [countSetP,widthSetP,← moreS] at r'
        exact quantSpan r' t)
    a (pairN c (unrollInit v d s p e j))
  simp only [unrollCase,unrollRule,unrollInit,fstPair,sndPair] at m
  exact m w k h q

theorem unboxBody (k : s ≤ₚ v) (w : wfM (pushM c (S s)) a ≠ Z)
    (h : Normal e) (u : machine.normal x) :
    Span v d (markN v (S s) Z a) Z
      (ageShift O (part s e a (alias s Z x))) (part s e a x) := by
  have p := openAll (d:=d) Z k w h u
  rw [countNil,Rows.widthNil,insXNil,insXNil] at p
  exact p

theorem unboxWire (k : s ≤ₚ v) (w : wfM (pushM c (S s)) a ≠ Z)
    (h : Normal e) (u : machine.normal x) :
    Span v d (unboxWireN v (S s) a) Z
      (opened (inside s e a x) (alias s Z x))
      (arr (equal (S s) (pt x) (pt x)) (double (interp (push e (S s) x) a))) := by
  rw [unboxWireN,openInside s h u (aliasNormal _ _ u),edge]
  have j := aliasCell k Z Z u
  rw [addZero] at j
  have b := regularCell v Z s (pt x)
  rw [skipInit] at b
  exact (wireEqual b j).arr (unboxBody k w h u).dbl

#print axioms openAll
#print axioms unboxWire
end Aperture.PRA.Finite.View
