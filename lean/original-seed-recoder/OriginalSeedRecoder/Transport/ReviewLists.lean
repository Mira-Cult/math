import OriginalSeedRecoder.Transport.ReviewValues
import OriginalSeedRecoder.Transport.ReviewGrammar

/-! Primitive recursion on a coded list, including lists of nonstandard
    length. The head of a nonempty list may itself be zero. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def listProfile : Profile := ⟨chooseZero arg .zero (constant 1),tl arg,.zero⟩
def ls (f : Q.ListFold) : Schema := ⟨f.machine,left arg,listProfile⟩

theorem listArity (x : M) : listProfile.mode x = cond x Z O := by
  simp only [Profile.mode,listProfile,at1,pra_eval];rfl
theorem listLeft (x : M) : listProfile.L x = tail x := by
  simp only [Profile.L,listProfile,at1,pra_eval]

theorem listSafe : listProfile.Safe M := by
  intro x h
  have nx : x ≠ Z := fun k => h (by rw [listArity,k,condZ])
  have b : listProfile.R x = Z := Equations.zero _
  rw [listLeft,b,addZ]
  exact tail_lt nx

variable (f : Q.ListFold)

theorem listSyntax (i : M) : (ls f).syntaxN i = F i := by
  simp only [Schema.syntaxN,ls,at1,pra_eval]

theorem listStart (i : M) : at1 (ls f).w.enter i =
    cond (F i) (ret (at1 f.nil (G i)))
      (req (pairN (tail (F i)) (G i)) (pairN (head (F i)) (G i))) := by
  simp only [ls,Q.ListFold.machine,at1,pra_eval]

theorem listEnd (i : M) : at1 (ls f).w.back i = ret (at1 f.cons i) := by
  simp only [ls,Q.ListFold.machine,at1,pra_eval]

theorem listValid : (ls f).Valid M := by
  refine ⟨listSafe,?_⟩
  intro i
  simp only [Schema.Local,listSyntax,show (ls f).geometry = listProfile from rfl,
    listArity,listLeft,listStart]
  by_cases h : F i = Z
  · rw [h,condZ,condZ];exact .inl ⟨rfl,_,rfl⟩
  · rw [condNZ h,condNZ h]
    exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨rfl,fun _ => ⟨_,listEnd ..⟩⟩⟩

theorem listOutput (l a : M) : (ls f).output (pairN l a) = listM f l a := by
  rw [Schema.output,listSyntax,fstPair];rfl

theorem listNil (a : M) : listM f Z a = at1 f.nil a := by
  rw [←listOutput]
  apply Schema.output0
  rw [listStart,fstPair,sndPair,condZ]

theorem listCons (x l a : M) : listM f (consN x l) a =
    at1 f.cons (pairN (pairN x a) (listM f l a)) := by
  rw [←listOutput]
  refine Schema.output1 _ (listValid f) (j:=pairN l a) (k:=pairN x a) ?_ ?_ ?_ ?_
  · rw [listSyntax,fstPair,show (ls f).geometry = listProfile from rfl,listArity,consN,condS]
  · rw [listStart,fstPair,sndPair,headCons,tailCons,consN,condS]
  · rw [listSyntax,listSyntax,fstPair,fstPair,show (ls f).geometry = listProfile from rfl,
      listLeft,tailCons]
  · rw [listOutput,listEnd]

#print axioms listCons

theorem clearNil (c : M) : clear c Z = O := by
  rw [clear,listNil];exact constE _ _
theorem clearCons (c x l : M) : clear c (consN x l) ≠ Z ↔ wfM c x ≠ Z ∧ clear c l ≠ Z := by
  rw [clear,listCons]
  unfold at1 Q.allWf
  simp only [pra_eval,andNZ];rfl
theorem countNil : count (Z:M) = Z := by
  rw [count,listNil];exact constE _ _
theorem countCons (x l : M) : count (consN x l) = S (count l) := by
  rw [count,listCons];simp only [at1,Q.size,pra_eval,count]

theorem moveNil (s : M) : move s Z = Z := by
  rw [move,listNil];exact constE _ _
theorem moveCons (s x l : M) : move s (consN x l) = consN (liftM s Z x) (move s l) := by
  rw [move,listCons];simp only [at1,Q.liftAll,pra_eval];rfl
theorem normList (l : M) : normL l = listM Q.canonList l Z := by
  simp only [normL,at1,Q.normList,pra_eval];rfl
theorem normNil : normL (Z:M) = Z := by
  rw [normList,listNil];exact constE _ _
theorem normCons (x l : M) : normL (consN x l) = consN (normF x) (normL l) := by
  rw [normList,listCons,normList];simp only [at1,Q.canonList,formE,pra_eval]

#print axioms clearCons
#print axioms moveCons
#print axioms normCons

theorem byLists (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (ctx : M → M → M)
    (change : Num fun u => ctx (F u) (G u))
    (nil : ∀ e, p Z e)
    (step : ∀ x l e, p l (ctx (consN x l) e) → p (consN x l) e)
    (l e : M) : p l e := by
  let child := (Num.arg.fst.tlN.pairCode change)
  have all : ∀ v : M, at1 test.code v = O := by
    apply treeInduction first _ [child.code]
    intro v ih
    rw [test.eval]
    rcases splitCons (F v) with h|⟨x,t,h⟩
    · rw [h];exact nil _
    · rw [h]
      have j := ih child.code (by simp)
      rw [child.eval,fE,fstPair,fE,test.eval,fstPair,sndPair] at j
      change (tail (F v) <ₚ F v → p (tail (F v)) (ctx (F v) (G v))) at j
      rw [h,tailCons] at j
      exact step _ _ _ (j (consGrows _ _))
  have h := (test.eval _).mp (all (pairN l e))
  rw [fstPair,sndPair] at h
  exact h

def listTerm (r : Q.ListFold) {a b : M → M} (x : Num a) (y : Num b) :
    Num fun u => listM r (a u) (b u) := by
  refine ⟨r.read x.code y.code,?_⟩
  intro u
  rw [at1,readListE]
  change listM r (at1 x.code u) (at1 y.code u) = _
  rw [x.eval,y.eval]

theorem countE (l : M) : count l = Rows.width l := by
  refine byLists (fun x _ => count x = Rows.width x)
    (Test.eq (listTerm Q.size Num.arg.fst Num.zero) (Num.unary Rows.widthCode Num.arg.fst))
    (fun _ e => e) Num.arg.snd ?_ ?_ l Z
  · intro e;rw [countNil,Rows.widthNil]
  · intro x t e h;rw [countCons,Rows.widthCons,h]
#print axioms countE
end Aperture.PRA.Finite.Checker
