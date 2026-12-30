import OriginalSeedRecoder.Transport.PrinterRead
import OriginalSeedRecoder.Transport.SourceTransportQuote

/-! The model-independent traversal for formula transport. The right child inherits the actual return value from the left. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Exec (eqvE less lessE small large ltLit)
namespace JourneyLaw
variable (J : Journey)
def sch : Schema := ⟨J.walk,left arg,fmProfile⟩
def atomJ := Walk.menu (left (left arg)) (fun r => J.atom r (right (left arg)) (right arg)) 8
def firstJ := Walk.menu (left (left arg)) (fun r => J.first r (right (left arg)) (right arg)) 8
def secondJ :=
  let v := right (left arg)
  Walk.menu (left (left v)) (fun r => J.second r (right (left v)) (right v) (right arg)) 8
def singleJ :=
  let v := right (left arg)
  Walk.menu (left (left v)) (fun r => J.finish r (right (left v)) (right v) (right arg) (constant 0)) 8
def doubleJ :=
  let v := right (left arg)
  let z := left v
  Walk.menu (left (left z)) (fun r => J.finish r (right (left z)) (right z) (right v) (right arg)) 8

def half (i w : M) := pairN (firstRet i) w
def full (i w y : M) := pairN (lastRet i w) y

theorem syntaxJ (i : M) : (sch J).syntaxN i = F i := by
  simp only [Schema.syntaxN,sch,at1,pra_eval]

theorem enterJ (i : M) :
    let t := F (F i)
    let d := G (F i)
    at1 (sch J).w.enter i =
      less t (lit 3) (ret (at1 (atomJ J) i))
        (req (pairN (eqv t (lit 3) d (less t (lit 7) (F d) (G d))) (at1 (firstJ J) i)) (firstRet i)) := by
  simp only [sch,Journey.walk,at1,lessE,eqvE,pra_eval];rfl

theorem againJ (i w : M) :
    let t := F (F i)
    let u := ret (at1 (singleJ J) (half i w))
    let y := req (pairN (G (G (F i))) (at1 (secondJ J) (half i w))) (lastRet i w)
    at1 (sch J).w.back (half i w) = less t (lit 4) u (less t (lit 7) y u) := by
  simp only [sch,Journey.walk,Walk.twoF,half,firstRet,at1,lessE,pra_eval];rfl

theorem finishJ (i w y : M) :
    at1 (sch J).w.back (full i w y) = ret (at1 (doubleJ J) (full i w y)) := by
  simp only [sch,Journey.walk,full,lastRet,O,at1,pra_eval];rfl

theorem safeJ : (sch J).Valid M := by
  refine ⟨fmSafe,?_⟩
  intro i
  simp only [Schema.Local,syntaxJ,show (sch J).geometry = fmProfile from rfl,
    fmArity,fmLeft,fmRight,enterJ]
  rcases fmCases (F (F i)) with h|h|⟨h,k⟩|⟨h,k⟩
  · simp only [small h]
    exact .inl ⟨True.intro,_,rfl⟩
  · have a : lit 3 ≤ₚ F (F i) := by rw [h];exact leR _
    have b : F (F i) <ₚ lit 4 := by rw [h];exact leR _
    simp only [large a,eqvHit _ _ h]
    refine .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨True.intro,fun w => ⟨at1 (singleJ J) (half i w),?_⟩⟩⟩
    rw [←half,againJ,small b]
  · have a := leTrans (leStep _) h
    have b := (ltNe h).symm
    simp only [large a,eqvMiss _ _ b,small k]
    refine .inr ⟨twoPositive,_,_,rfl,fstPair ..,.inr ⟨twoNotOne,fun w =>
      ⟨pairN (G (G (F i))) (at1 (secondJ J) (half i w)),lastRet i w,?_,fstPair ..,
        fun y => ⟨at1 (doubleJ J) (full i w y),?_⟩⟩⟩⟩
    · have c : lit 4 ≤ₚ F (F i) := h
      rw [←half,againJ,large c,small k]
    · exact finishJ J i w y
  · have a := leTrans (leStep _) h
    have b := (ltNe h).symm
    simp only [large a,eqvMiss _ _ b,large k]
    refine .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨True.intro,fun w => ⟨at1 (singleJ J) (half i w),?_⟩⟩⟩
    have c : lit 4 ≤ₚ F (F i) := h
    rw [←half,againJ,large c,large k]

#print axioms safeJ

def runJ (x p : M) := result J.walk (quadruple x) (pairN x p)

theorem outJ (x p : M) : (sch J).output (pairN x p) = runJ J x p := by
  rw [Schema.output,syntaxJ,fstPair];rfl

theorem leafJ {t : M} (h : t <ₚ lit 3) (d p : M) :
    runJ J (pairN t d) p = at1 (atomJ J) (pairN (pairN t d) p) := by
  rw [←outJ]
  apply Schema.output0
  simp only [enterJ,fstPair,sndPair,small h]

theorem negJ (d p : M) :
    let i := pairN (pairN (lit 3) d) p
    runJ J (pairN (lit 3) d) p = at1 (singleJ J) (half i (runJ J d (at1 (firstJ J) i))) := by
  dsimp only
  let i := pairN (pairN (lit 3) d) p
  rw [←outJ]
  refine Schema.output1 _ (safeJ J) (j:=pairN d (at1 (firstJ J) i)) (k:=firstRet i) ?_ ?_ ?_ ?_
  · simp only [syntaxJ,fstPair,show (sch J).geometry = fmProfile from rfl,fmArity,
      large (leR _),eqvHit _ _ rfl]
  · simp only [i,enterJ,fstPair,sndPair,large (leR _),eqvHit _ _ rfl]
  · simp only [syntaxJ,fstPair,sndPair,show (sch J).geometry = fmProfile from rfl,
      fmLeft,eqvHit _ _ rfl]
  · have h : F (F i) <ₚ lit 4 := by rw [show F (F i) = lit 3 by simp only [i,fstPair]];exact leR _
    rw [outJ,←half,againJ,small h]

theorem pairJ {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (d p : M) :
    let i := pairN (pairN t d) p
    let w := runJ J (F d) (at1 (firstJ J) i)
    let y := runJ J (G d) (at1 (secondJ J) (half i w))
    runJ J (pairN t d) p = at1 (doubleJ J) (full i w y) := by
  dsimp only
  let i := pairN (pairN t d) p
  let w := runJ J (F d) (at1 (firstJ J) i)
  have k := leTrans (leStep _) lo
  have n := (ltNe lo).symm
  rw [←outJ]
  refine Schema.output2 _ (safeJ J) (j:=pairN (F d) (at1 (firstJ J) i)) (k:=firstRet i)
    (a:=pairN (G d) (at1 (secondJ J) (half i w))) (b:=lastRet i w) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [syntaxJ,fstPair,show (sch J).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,small hi];exact twoPositive
  · simp only [syntaxJ,fstPair,show (sch J).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,small hi];exact twoNotOne
  · simp only [i,enterJ,fstPair,sndPair,large k,eqvMiss _ _ n,small hi]
  · simp only [syntaxJ,fstPair,sndPair,show (sch J).geometry = fmProfile from rfl,
      fmLeft,eqvMiss _ _ n,small hi]
  · have e : lit 4 ≤ₚ t := lo
    rw [outJ,←half,againJ]
    simp only [i,w,fstPair,sndPair,large e,small hi]
  · simp only [syntaxJ,fstPair,sndPair,show (sch J).geometry = fmProfile from rfl,
      fmRight,eqvMiss _ _ n,small hi]
  · rw [outJ]
    exact finishJ J i w _

theorem quantJ {t : M} (h : lit 7 ≤ₚ t) (d p : M) :
    let i := pairN (pairN t d) p
    runJ J (pairN t d) p = at1 (singleJ J) (half i (runJ J (G d) (at1 (firstJ J) i))) := by
  dsimp only
  let i := pairN (pairN t d) p
  have lo : lit 3 <ₚ t := leTrans (ltLit (show 3 < 7 by decide)) h
  have k := leTrans (leStep _) lo
  have n := (ltNe lo).symm
  rw [←outJ]
  refine Schema.output1 _ (safeJ J) (j:=pairN (G d) (at1 (firstJ J) i)) (k:=firstRet i) ?_ ?_ ?_ ?_
  · simp only [syntaxJ,fstPair,show (sch J).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,large h]
  · simp only [i,enterJ,fstPair,sndPair,large k,eqvMiss _ _ n,large h]
  · simp only [syntaxJ,fstPair,sndPair,show (sch J).geometry = fmProfile from rfl,
      fmLeft,eqvMiss _ _ n,large h]
  · have e : lit 4 ≤ₚ t := lo
    rw [outJ,←half,againJ]
    simp only [i,fstPair,large e,large h]

#print axioms pairJ
end JourneyLaw
end Aperture.PRA.Finite.Expr.Plain
