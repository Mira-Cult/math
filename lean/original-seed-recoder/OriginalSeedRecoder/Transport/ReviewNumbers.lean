import OriginalSeedRecoder.Transport.ReviewValues

/-! Term recursion in any model. Every numerical tag ≥3 takes the
    binary branch even when it is not a well-formed arithmetic term. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqv eqvE eqvHit eqvMiss less lessE small large leOrLt)

def nProfile : Profile where
  arity := ltIf (left arg) (constant 2) .zero
    (eqIf (left arg) (constant 2) (constant 1) (constant 2))
  left := eqIf (left arg) (constant 2) (right arg) (left (right arg))
  right := eqIf (left arg) (constant 2) .zero (right (right arg))

theorem nArity (x : M) : nProfile.mode x =
    less (F x) (lit 2) Z (eqv (F x) (lit 2) O (lit 2)) := by
  simp only [Profile.mode,nProfile,at1,lessE,eqvE,pra_eval];rfl
theorem nLeft (x : M) : nProfile.L x = eqv (F x) (lit 2) (G x) (F (G x)) := by
  simp only [Profile.L,nProfile,at1,eqvE,pra_eval]
theorem nRight (x : M) : nProfile.R x = eqv (F x) (lit 2) Z (G (G x)) := by
  simp only [Profile.R,nProfile,at1,eqvE,pra_eval]

theorem nSafe : nProfile.Safe M := by
  intro x h
  rw [nArity] at h
  rcases leOrLt (lit 2) (F x) with e|e
  · apply leTrans _ (strictData (leTrans (leLiteral (show 1 ≤ 2 by decide)) e))
    rw [nLeft,nRight]
    by_cases k : F x = lit 2
    · rw [eqvHit _ _ k,eqvHit _ _ k,addZ];exact leR _
    · rw [eqvMiss _ _ k,eqvMiss _ _ k];exact leSucc (pairedSum _)
  · rw [small e] at h;exact (h rfl).elim

def ns (f : Q.NumFold) : Schema := ⟨f.walk,left arg,nProfile⟩
def nClose (f : Q.NumFold) (t x y : M) := at1 f.close (pairN t (pairN x y))

variable (f : Q.NumFold)
theorem nSyntax (i : M) : (ns f).syntaxN i = F i := by
  simp only [Schema.syntaxN,ns,at1,pra_eval]

theorem nStart (i : M) : let t := F (F i);let d := G (F i);let a := G i
    at1 (ns f).w.enter i =
    less t (lit 2) (ret (at1 f.atom i))
      (eqv t (lit 2) (req (pairN d a) (frameD t Z))
        (req (pairN (F d) a) (pairN O (pairN t (pairN (G d) a))))) := by
  simp only [ns,Q.NumFold.walk,at1,lessE,eqvE,pra_eval,frameD];rfl

theorem nEnd (t x y : M) : at1 (ns f).w.back (pairN (frameD t x) y) =
    ret (nClose f t x y) := by
  simp only [ns,Q.NumFold.walk,at1,nClose,frameD,pra_eval]

theorem nNext (t x y : M) :
    at1 (ns f).w.back (pairN (pairN O (pairN t x)) y) = req x (frameD t y) := by
  simp only [ns,Q.NumFold.walk,at1,O,frameD,pra_eval];rfl

theorem nValid : (ns f).Valid M := by
  refine ⟨nSafe,?_⟩
  intro i
  simp only [Schema.Local,nSyntax,show (ns f).geometry = nProfile from rfl,
    nArity,nLeft,nRight,nStart]
  rcases leOrLt (lit 2) (F (F i)) with a|a
  · rw [large a,large a]
    by_cases b : F (F i) = lit 2
    · simp only [eqvHit _ _ b]
      exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨by first | rfl | exact True.intro,
        fun v => ⟨_,nEnd ..⟩⟩⟩
    · simp only [eqvMiss _ _ b]
      exact .inr ⟨twoPositive,_,_,rfl,fstPair ..,.inr ⟨twoNotOne,fun v =>
        ⟨_,_,nNext ..,fstPair ..,fun u => ⟨_,nEnd ..⟩⟩⟩⟩
  · rw [small a,small a]
    exact .inl ⟨rfl,_,rfl⟩

theorem nOutput (x a : M) : (ns f).output (pairN x a) = numM f a x := by
  rw [Schema.output,nSyntax,fstPair];rfl

theorem nAtom {t : M} (h : t <ₚ lit 2) (a d : M) :
    numM f a (pairN t d) = at1 f.atom (pairN (pairN t d) a) := by
  rw [←nOutput]
  apply Schema.output0
  simp only [nStart,fstPair,sndPair,small h]

theorem nSucc (a d : M) :
    numM f a (pairN (lit 2) d) = nClose f (lit 2) Z (numM f a d) := by
  rw [←nOutput]
  refine Schema.output1 _ (nValid f) (j:=pairN d a) (k:=frameD (lit 2) Z) ?_ ?_ ?_ ?_
  · simp only [nSyntax,fstPair,show (ns f).geometry = nProfile from rfl,
      nArity,large (leR _),eqvHit _ _ rfl]
  · simp only [nStart,fstPair,sndPair,large (leR _),eqvHit _ _ rfl]
  · simp only [nSyntax,fstPair,sndPair,show (ns f).geometry = nProfile from rfl,
      nLeft,eqvHit _ _ rfl]
  · rw [nOutput,nEnd]

theorem nPair {t : M} (h : lit 2 <ₚ t) (a d : M) :
    numM f a (pairN t d) = nClose f t (numM f a (F d)) (numM f a (G d)) := by
  have k := leTrans (leStep _) h
  have n := (ltNe h).symm
  rw [←nOutput]
  refine Schema.output2 _ (nValid f) (j:=pairN (F d) a)
    (k:=pairN O (pairN t (pairN (G d) a))) (a:=pairN (G d) a)
    (b:=frameD t (numM f a (F d))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [nSyntax,fstPair,show (ns f).geometry = nProfile from rfl,
      nArity,large k,eqvMiss _ _ n];exact twoPositive
  · simp only [nSyntax,fstPair,show (ns f).geometry = nProfile from rfl,
      nArity,large k,eqvMiss _ _ n];exact twoNotOne
  · simp only [nStart,fstPair,sndPair,large k,eqvMiss _ _ n]
  · simp only [nSyntax,fstPair,sndPair,show (ns f).geometry = nProfile from rfl,
      nLeft,eqvMiss _ _ n]
  · rw [nOutput,nNext]
  · simp only [nSyntax,fstPair,sndPair,show (ns f).geometry = nProfile from rfl,
      nRight,eqvMiss _ _ n]
  · rw [nOutput,nEnd]

#print axioms nAtom
#print axioms nSucc
#print axioms nPair
end Aperture.PRA.Finite.Checker
