import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaIterator
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN)
open Exec (eqv eqvHit eqvMiss less leOrLt)
open View (numeral atNum arr vArr vAtNum hArr hAtNum vWk hWk vArrow vUni supSame supZero)
variable {M : Type} [Ops M] [Model M]
variable {v d a b c x y z i : M}


/-! An induction packet is a single polymorphic product. Its de Bruijn
shift and its age shift are different operations. The former cancels on
opening; the latter is discharged by two printed blank wires. -/

def resume (a b c : M) := arr (arr a (arr b c)) c
def unitTag (x : M) := atNum x (number Z)
def pkg (a b : M) :=
  uni (resume (ageShift Z (wk a)) (ageShift Z (wk b)) (unitTag (variableN Z)))

declare_model_quote qresume for resume [a, b, c] at v

declare_model_quote qunitTag for unitTag [a] at v

declare_model_quote qpkg for pkg [a, b] at v


theorem vUnit (x : M) : valid (unitTag x) := vAtNum ..
theorem hUnit (x : M) : height (unitTag x) = Z := hAtNum ..

theorem vResume (u : valid a) (l : valid b) (m : valid c) : valid (resume a b c) :=
  vArr (vArr u (vArr l m)) m

theorem hResume (u : valid a) (l : valid b) (m : valid c) :
    height (resume a b c) =
      S (S (supN (height a) (S (supN (height b) (height c))))) := by
  rw [resume,hArr (vArr u (vArr l m)) m,hArr u (vArr l m),hArr l m,View.supLeft]
  have j := (supLe.mp (leR (supN (height b) (height c)))).2
  have k := (supLe.mp (leR (supN (height a) (S (supN (height b) (height c)))))).2
  exact leTrans (leTrans j (leStep _)) (leTrans k (leStep _))

theorem hPkg (u : valid a) (l : valid b) :
    height (pkg a b) = S (S (S (supN (height a) (S (height b))))) := by
  rw [pkg,heightUni,hResume (ageMobile (vWk u) _) (ageMobile (vWk l) _) (vUnit _),
    heightAge (vWk u),heightAge (vWk l),hWk u,hWk l,hUnit,supZero]

theorem vPkg (u : valid a) (l : valid b) : valid (pkg a b) :=
  vUni (vResume (ageMobile (vWk u) _) (ageMobile (vWk l) _) (vUnit _))

theorem chResume (t a b c : M) : changeAt t (resume a b c) =
    resume (changeAt t a) (changeAt t b) (changeAt t c) := by simp only [resume,View.chArr]

theorem chUnit (t x : M) : changeAt t (unitTag x) = unitTag (changeAt t x) := by
  rw [unitTag,View.chAtNum,View.chNumber];rfl

theorem chPkg (t : M) (u : mobile Z a) (l : mobile Z b) :
    changeAt t (pkg a b) = pkg (changeAt t a) (changeAt t b) := by
  have x : mobile Z (wk a) := mobileShift u Z O
  have y : mobile Z (wk b) := mobileShift l Z O
  rw [pkg,changeUni,chResume,(changeLaws x _).2.2,(changeLaws y _).2.2,chUnit,View.chFresh]
  rw [View.chWk,View.chWk];rfl

theorem wkPkg (u : mobile Z a) (l : mobile Z b) :
    wk (pkg a b) = pkg (wk a) (wk b) := by
  rw [← View.chRaise,chPkg _ u l,View.chRaise,View.chRaise]

theorem goodPkg (u : Good a) (l : Good b) : Good (pkg a b) := by
  constructor
  · rw [← View.chNormal,chPkg _ u.2 l.2,View.chStrong u.1,View.chStrong l.1]
  · exact (mobileUni ..).mpr (vResume u.weaker.raised.validity l.weaker.raised.validity (vUnit _))

theorem openPair (u : Good a) (l : Good b) (h : machine.normal i) :
    opened (resume (ageShift Z (wk a)) (ageShift Z (wk b)) (unitTag (variableN Z))) i =
      resume (ageShift Z a) (ageShift Z b) (unitTag i) := by
  have p : changeAt (plugging Z i) (ageShift Z (wk a)) = ageShift Z a := by
    rw [(changeLaws u.weaker.2 _).2.2,changePlug];exact congrArg _ (openedWk _ _ u.1)
  have q : changeAt (plugging Z i) (ageShift Z (wk b)) = ageShift Z b := by
    rw [(changeLaws l.weaker.2 _).2.2,changePlug];exact congrArg _ (openedWk _ _ l.1)
  rw [opened,← changePlug,chResume,p,q,chUnit,changePlug]
  exact congrArg _ (congrArg unitTag (freshOpen h))

theorem pkgWire (v : M) (u : Good a) (l : Good b) (n : machine.normal c) (j : valid c)
    (k : height (resume a b c) ≤ₚ d) :
    Wired nativeB v d (prodWireN v)
      (resume (ageShift Z a) (ageShift Z b) (unitTag (name (wk c)))) (resume a b c) := by
  have bound := k
  rw [hResume u.validity l.validity j] at bound
  let t := unitTag (name (wk c))
  have tu : valid t := vUnit _
  have ta : valid (ageShift Z a) := u.raised.validity
  have tb : valid (ageShift Z b) := l.raised.validity
  have e : height a ≤ₚ supN (height a) (S (supN (height b) (height c))) := (supLe.mp (leR _)).1
  have f : S (supN (height b) (height c)) ≤ₚ supN (height a) (S (supN (height b) (height c))) :=
    (supLe.mp (leR _)).2
  have g : height b ≤ₚ supN (height b) (height c) := (supLe.mp (leR _)).1
  have r : height c ≤ₚ supN (height b) (height c) := (supLe.mp (leR _)).2
  have p := leTrans (leStep _) bound
  have q := leTrans (leStep _) p
  have j1 := leTrans f q
  have j2 := leTrans (leStep _) j1
  have w : View.Wire v d (hitWN v O) Z t c :=
    View.hitZero v ((readArgs ..).mpr (openedWk c _ n).symm) j (leTrans r j2)
  have l1 : supN (height a) (S (height b)) ≤ₚ supN (height a) (S (supN (height b) (height c))) :=
    supLe.mpr ⟨e,leTrans (leSucc g) f⟩
  apply View.Wire.out
  refine View.wireArr (View.wireArr (View.wireBlank u.2 (leTrans e q))
    (View.wireArr (View.wireBlank l.2 (leTrans g j2)) w ?_ ?_) ?_ ?_) w ?_ k
  · rw [hArr tb tu,heightAge l.validity,hUnit,supZero]
    exact leTrans (leSucc g) j1
  · rw [hArr l.validity j];exact j1
  · rw [hArr ta (vArr tb tu),hArr tb tu,heightAge u.validity,heightAge l.validity,hUnit,supZero]
    exact leTrans (leSucc l1) p
  · rw [hArr u.validity (vArr l.validity j),hArr l.validity j];exact p
  · change height (resume _ _ t) ≤ₚ d
    rw [hResume ta tb tu,heightAge u.validity,heightAge l.validity,hUnit,supZero]
    exact leTrans (leSucc (leSucc l1)) bound

#print axioms goodPkg
#print axioms openPair
#print axioms pkgWire
end Aperture.PRA.Finite.Expr.Plain
