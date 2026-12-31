import GradedClockArithmetic.ArithInduction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open Candidate L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def Shortens (p:PR 1):Prop:=
  ∀ s:M,at1 p s=s∨F (at1 p s)<ₚ F s

theorem scanEnough {p:PR 1}(H:Shortens (M:=M) p)(w s:M):
    at1 p (run p w (pairN w s))=run p w (pairN w s):=by
  let f:=fun i=>run p i (pairN w s)
  have t:∀ i,at1 p (f i)=f i∨i ⊕ₚ F (f i) ≤ₚ w:=by
    refine Model.induction (fun i=>at1 p (f i)=f i∨i ⊕ₚ F (f i) ≤ₚ w)
      (by unfold f;pra_matrix) ?_ ?_
    · right;rw [addZero];simp only [f,runZ,fstPair];exact leR _
    · intro i ih
      have e:f (S i)=at1 p (f i):=runS ..
      rw [e]
      rcases H (f i) with st|lt
      · left;rw [st,st]
      · rcases ih with st|b
        · rw [st] at lt;exact (notLT _ lt).elim
        · right
          rw [addSucc,←addS]
          exact leTrans (leAddLeft i lt) b
  rcases t w with st|b
  · exact st
  · rcases H (f w) with st|lt
    · exact st
    · have u:=leTrans (leAddLeft w lt) b
      rw [addS] at u
      exact (notLT _ (leTrans (leSucc (leParts _ _)) u)).elim

def scan (p:PR 1)(w s:M):=run p w (pairN w s)
theorem scanPush {p:PR 1}(H:Shortens (M:=M) p){i w s t:M}
    (e:at1 p (pairN (consN i w) s)=pairN w t):
    scan p (consN i w) s=scan p w t:=by
  unfold scan
  rw [show consN i w=S (pairN i w) by rfl,Arithmetic.runFirst]
  change run p (pairN i w) (at1 p (pairN (consN i w) s))=run p w (pairN w t)
  rw [e]
  exact pad rfl (scanEnough H w t) (sndSmall i w)

def safeReverse : PR 1 := chooseZero (one first (.proj 0)) (.proj 0) reverseStep
theorem reverseStop (s:M):at1 safeReverse (pairN Z s)=pairN Z s:=by
  unfold at1 safeReverse
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval]
theorem safeReverseOne (a w t:M):at1 safeReverse (pairN (consN a w) t)=pairN w (consN a t):=by
  unfold safeReverse at1
  rw [chooseE,oneE,Equations.proj]
  change cond (F (pairN (consN a w) t)) _ _=_
  rw [fstPair,condNZ (show consN a w≠Z from Equations.nz _)]
  exact reverseOne a w t
theorem reverseShort : Shortens (M:=M) safeReverse:=by
  intro z
  rw [←decodePair z]
  rcases splitWord (F z) with h|⟨i,w,h⟩
  · rw [h,reverseStop];exact .inl rfl
  · rw [h,safeReverseOne,fstPair,fstPair];exact .inr (consGrows i w)
def rev (w s:M):=G (scan safeReverse w s)
def cat (w u:M):=rev (rev w Z) u
theorem revZero (s:M):rev Z s=s:=by rw [rev,scan,runZ,sndPair]
theorem revPush (i w s:M):rev (consN i w) s=rev w (consN i s):=
  congrArg G (scanPush reverseShort (safeReverseOne i w s))
def prRev {n:Nat}(w s:PR n):PR n:=prG (two (iterate safeReverse) w (pair w s))
def prCat {n:Nat}(w s:PR n):PR n:=prRev (prRev w (constant 0)) s
theorem prRevE {n:Nat}(w s:PR n)(xs:Fin n→M):
    eval (prRev w s) xs=rev (eval w xs) (eval s xs):=by
  rw [prRev,prGE,twoE,pairE];rfl
theorem prCatE {n:Nat}(w s:PR n)(xs:Fin n→M):
    eval (prCat w s) xs=cat (eval w xs) (eval s xs):=by
  rw [prCat,prRevE,prRevE,constE];rfl

theorem catZero (u:M):cat Z u=u:=by rw [cat,revZero,revZero]

theorem revDouble {B:Nat→M→Prop}(I:FullInduction B)(w u v:M):
    rev (rev w u) v=rev u (rev (rev w Z) v):=by
  let r:Relation 2:=.all (eqF (prRev (prRev (.proj 1) (.proj 0)) (.proj 2))
      (prRev (.proj 0) (prRev (prRev (.proj 1) (constant 0)) (.proj 2))))
  have e (x:M):modelHolds B r (args2 x v)↔
      ∀ y,rev (rev x y) v=rev y (rev (rev x Z) v):=by
    simp only [r,modelHolds,eqModel,prRevE,Equations.proj,constE];rfl
  apply I.word r (fun _=>v) (p:=fun x=>∀ y,rev (rev x y) v=rev y (rev (rev x Z) v)) ?_ ?_ ?_ w u
  · intro x
    have h:(Fin.cases x (fun _ : Fin 1=>v))=args2 x v:=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
    rw [h];exact e x
  · intro y; rw [revZero,revZero,revZero]
  · intro i t ih y
    rw [revPush,revPush,ih (consN i y),ih (consN i Z),revPush,revPush,revZero]

theorem catPush {B:Nat→M→Prop}(I:FullInduction B)(i w u:M):
    cat (consN i w) u=consN i (cat w u):=by
  rw [cat,revPush,revDouble I,revPush,revZero];rfl
theorem catNil {B:Nat→M→Prop}(I:FullInduction B)(w:M):cat w Z=w:=by
  let r:Relation 1:=eqF (prCat (.proj 0) (constant 0)) (.proj 0)
  apply I.word r Fin.elim0 (p:=fun x=>cat x Z=x) ?_ (catZero _) ?_ w
  · intro x; simp only [r,eqModel,prCatE,Equations.proj,constE];rfl
  · intro i t ih;rw [catPush I,ih]
theorem catAssoc {B:Nat→M→Prop}(I:FullInduction B)(w u v:M):
    cat (cat w u) v=cat w (cat u v):=by
  let r:Relation 3:=eqF (prCat (prCat (.proj 0) (.proj 1)) (.proj 2))
    (prCat (.proj 0) (prCat (.proj 1) (.proj 2)))
  apply I.word r (args2 u v) ?_ ?_ ?_ w
  · intro x; simp only [r,eqModel,prCatE,Equations.proj];rfl
  · rw [catZero,catZero]
  · intro i t ih;rw [catPush I,catPush I,catPush I,ih]

theorem advanceFail (p:PR 2)(w:M):at1 (advance p) (pairN w Z)=pairN w Z:=by
  unfold at1 advance
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval]
  rcases casesZS w with e|⟨v,e⟩
  · rw [e,condZ]
  · rw [e,condS]
theorem advanceShort (p:PR 2):Shortens (M:=M) (advance p):=by
  intro z;rw [←decodePair z]
  rcases splitWord (F z) with e|⟨i,w,e⟩
  · rw [e,advanceStop];exact .inl rfl
  · rw [e]
    rcases casesZS (G z) with h|⟨v,h⟩
    · rw [h,advanceFail];exact .inl rfl
    · rw [h,advanceLive,fstPair,fstPair];exact .inr (consGrows i w)
def finish (p:PR 2)(w s:M):=G (scan (advance p) w s)
theorem finishZero (p:PR 2)(s:M):finish p Z s=s:=by rw [finish,scan,runZ,sndPair]
theorem finishFail (p:PR 2)(w:M):finish p w Z=Z:=by
  rw [finish,scan,runStable (advanceFail p w),sndPair]
theorem finishPush (p:PR 2)(i w s:M):finish p (consN i w) (S s)=finish p w (at2 p s i):=
  congrArg G (scanPush (advanceShort p) (advanceLive p i w s))
def prFinish {n:Nat}(p:PR 2)(w s:PR n):PR n:=
  prG (two (iterate (advance p)) w (pair w s))
theorem prFinishE {n:Nat}(p:PR 2)(w s:PR n)(xs:Fin n→M):
    eval (prFinish p w s) xs=finish p (eval w xs) (eval s xs):=by
  rw [prFinish,prGE,twoE,pairE];rfl

theorem finishCat {B:Nat→M→Prop}(I:FullInduction B)(p:PR 2)(w u s:M):
    finish p (cat w u) s=finish p u (finish p w s):=by
  let r:Relation 2:=.all (eqF (prFinish p (prCat (.proj 1) (.proj 2)) (.proj 0))
      (prFinish p (.proj 2) (prFinish p (.proj 1) (.proj 0))))
  have e (x:M):modelHolds B r (args2 x u)↔
      ∀ y,finish p (cat x u) y=finish p u (finish p x y):=by
    simp only [r,modelHolds,eqModel,prFinishE,prCatE,Equations.proj];rfl
  apply I.word r (fun _=>u) (p:=fun x=>∀ y,finish p (cat x u) y=finish p u (finish p x y)) ?_ ?_ ?_ w s
  · intro x
    have h:(Fin.cases x (fun _ : Fin 1=>u))=args2 x u:=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
    rw [h];exact e x
  · intro y;rw [catZero,finishZero]
  · intro i t ih y
    rcases casesZS y with h|⟨z,h⟩
    · rw [h,finishFail,finishFail,finishFail]
    · rw [h,catPush I,finishPush,ih,finishPush]

#print axioms scanEnough
#print axioms catAssoc
#print axioms finishCat
end Aperture.Graded.ArrowFloor.Model
