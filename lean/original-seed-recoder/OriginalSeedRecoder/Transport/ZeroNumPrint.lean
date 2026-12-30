import OriginalSeedRecoder.Transport.SourceAlgebra
import OriginalSeedRecoder.Transport.ReviewCanonNum
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open Exec (ltLit)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Checker (nArity nLeft nRight nProfile nSafe)
namespace NumberPrint

/-! Unlike source well-formedness, `numberMachine` consumes only the **left**
child of a malformed node with tag at least five. Its profile includes this
branch explicitly. The transfer theorem uses checked canonicality rather than
inferring it from well-formedness. -/

def mode : Profile :=
  { nProfile with arity := ltIf (left arg) (constant 5) nProfile.arity (constant 1) }

def rule : Schema := ⟨numberMachine,left arg,mode⟩

theorem modeEq (x : M) : mode.mode x = less (F x) (lit 5) (nProfile.mode x) O := by
  simp only [Profile.mode,mode,at1,lessE,pra_eval];rfl

theorem safe : mode.Safe M := by
  intro x h
  apply nSafe x
  rw [modeEq] at h
  rcases leOrLt (lit 5) (F x) with a|a
  · rw [nArity,large (leTrans (leLiteral (show 2 ≤ 5 by decide)) a),
      eqvMiss _ _ (ltNe (leTrans (ltLit (show 2 < 5 by decide)) a)).symm]
    exact twoPositive
  · rw [small a] at h;exact h

theorem syntaxE (i : M) : rule.syntaxN i = F i := by
  simp only [Schema.syntaxN,rule,at1,pra_eval]

theorem enterE (i : M) : let t := F (F i); let d := G (F i); let u := G i
    at1 rule.w.enter i =
    cond t (ret (useN (G (G u)) (slot d (F (G u)))))
      (eqv t O (ret zeroN)
        (req (pairN (eqv t (lit 2) d (F d)) u)
          (pairN (P (P t)) (pairN (G d) u)))) := by
  simp only [rule,numberMachine,Walk.pick,Exec.getAtE,at1,eqvE,pra_eval]
  rfl

theorem backE (t b u x : M) :
    at1 rule.w.back (pairN (pairN t (pairN b u)) x) =
    cond t (ret (riseN x))
      (less t (lit 3) (req (pairN b (eqv t O u (pairN (F u) (pairN (F (G u)) (S (G (G u)))))))
        (pairN (S (S t)) (pairN x u)))
        (ret (eqv t (lit 3) (plusN (F u) b x) (timesN (F u) b x)))) := by
  simp only [rule,numberMachine,at1,eqvE,lessE,pra_eval,fstPair,sndPair]
  rfl

theorem valid : rule.Valid M := by
  refine ⟨safe,?_⟩
  intro i
  simp only [Schema.Local,syntaxE,show rule.geometry = mode from rfl,
    modeEq,nArity,show mode.L = nProfile.L (M:=M) from rfl,
    show mode.R = nProfile.R (M:=M) from rfl,nLeft,nRight,enterE]
  generalize F (F i) = t
  rcases casesZS t with rfl|⟨k,rfl⟩
  · rw [small (show Z <ₚ (lit 5 : M) from ltLit (show 0 < 5 by decide)),small (show Z <ₚ (lit 2 : M) from ltLit (show 0 < 2 by decide)),condZ]
    exact .inl ⟨rfl,_,rfl⟩
  rw [condNZ (Equations.nz _)]
  rcases casesZS k with rfl|⟨k,rfl⟩
  · rw [small (show S Z <ₚ (lit 5 : M) from ltLit (show 1 < 5 by decide)),small (show S Z <ₚ (lit 2 : M) from ltLit (show 1 < 2 by decide)),eqvHit _ _ (show (S Z : M) = O from rfl)]
    exact .inl ⟨rfl,_,rfl⟩
  have ne : S (S k) ≠ O := fun e => Equations.nz k (Equations.inj _ _ e)
  rw [eqvMiss _ _ ne,predS,predS]
  rcases casesZS k with rfl|⟨k,rfl⟩
  · rw [small (show S (S Z) <ₚ (lit 5 : M) from ltLit (show 2 < 5 by decide)),large (show lit 2 ≤ₚ (S (S Z) : M) from leR _)]
    simp only [eqvHit _ _ (show (S (S Z) : M) = lit 2 from rfl)]
    exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨True.intro,fun x =>
      ⟨_,by rw [backE,condZ]⟩⟩⟩
  have a : lit 2 <ₚ S (S (S k)) := leSucc (leSucc (leSucc (leZ k)))
  simp only [large (leTrans (leStep _) a),eqvMiss _ _ (ltNe a).symm]
  rcases leOrLt (lit 3) (S k) with b|b
  · rw [large (show lit 5 ≤ₚ S (S (S k)) from leSucc (leSucc b))]
    exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨rfl,fun x =>
      ⟨_,by rw [backE,condS,large b]⟩⟩⟩
  · rw [small (show S (S (S k)) <ₚ lit 5 from leSucc (leSucc b))]
    refine .inr ⟨twoPositive,_,_,rfl,fstPair ..,.inr ⟨twoNotOne,?_⟩⟩
    intro x
    rw [backE,condS,small b]
    exact ⟨_,_,rfl,fstPair ..,fun y =>
      ⟨_,by rw [backE,condS,large (show lit 3 ≤ₚ S (S (S k)) from a)]⟩⟩

def argAt (v n l x : M) := pairN x (pairN v (pairN n l))

theorem resultAt (v n l x : M) : rule.output (argAt v n l x) = numberN v n l x := by
  rw [Schema.output,syntaxE,argAt,fstPair];rfl

theorem var (v n l i : M) :
    numberN v n l (pairN Z i) = useN l (slot i n) := by
  rw [← resultAt]
  apply Schema.output0
  simp only [argAt,enterE,fstPair,sndPair,condZ]

theorem zero (v n l i : M) :
    numberN v n l (pairN O i) = zeroN := by
  rw [← resultAt]
  apply Schema.output0
  simp only [argAt,enterE,fstPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _),eqvHit _ _ rfl]

theorem succ (v n l i : M) :
    numberN v n l (pairN (lit 2) i) = riseN (numberN v n l i) := by
  rw [← resultAt]
  refine Schema.output1 _ valid (j:=argAt v n l i)
    (k:=pairN Z (pairN (G i) (pairN v (pairN n l)))) ?_ ?_ ?_ ?_
  · simp only [syntaxE,argAt,fstPair,show rule.geometry = mode from rfl,modeEq,
      small (ltLit (show 2 < 5 by decide)),nArity,large (leR _),eqvHit _ _ rfl]
  · simp only [argAt,enterE,fstPair,sndPair,condNZ twoPositive,eqvMiss _ _ twoNotOne,
      eqvHit _ _ rfl,show P (P (lit 2 : M)) = Z by
        change P (P (S (S Z))) = _;rw [predS,predS]]
  · simp only [syntaxE,argAt,fstPair,sndPair,show rule.geometry.L = nProfile.L (M:=M) from rfl,
      nLeft,eqvHit _ _ rfl]
  · rw [resultAt,backE,condZ]

theorem plus (v n l i : M) :
    numberN v n l (pairN (lit 3) i) =
      plusN v (numberN v n l (F i)) (numberN v n l (G i)) := by
  have ne : (lit 3 : M) ≠ O := (ltNe (ltLit (show 1 < 3 by decide))).symm
  have ne2 := (ltNe (ltLit (M:=M) (show 2 < 3 by decide))).symm
  have le := leLiteral (M:=M) (show 2 ≤ 3 by decide)
  have e : P (P (lit 3 : M)) = lit 1 := by
    change P (P (S (S (lit 1)))) = _;rw [predS,predS]
  let env := pairN v (pairN n l)
  rw [← resultAt]
  refine Schema.output2 _ valid (j:=argAt v n l (F i))
    (k:=pairN (lit 1) (pairN (G i) env)) (a:=argAt v n l (G i))
    (b:=pairN (lit 3) (pairN (numberN v n l (F i)) env)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [syntaxE,argAt,fstPair,show rule.geometry = mode from rfl,modeEq,
      small (ltLit (show 3 < 5 by decide)),nArity,large le,eqvMiss _ _ ne2];exact twoPositive
  · simp only [syntaxE,argAt,fstPair,show rule.geometry = mode from rfl,modeEq,
      small (ltLit (show 3 < 5 by decide)),nArity,large le,eqvMiss _ _ ne2];exact twoNotOne
  · simp only [argAt,env,enterE,fstPair,sndPair,e,condNZ (Checker.rootPositive (show 1 ≤ 3 by decide)),
      eqvMiss _ _ ne,eqvMiss _ _ ne2]
  · simp only [syntaxE,argAt,fstPair,sndPair,show rule.geometry.L = nProfile.L (M:=M) from rfl,
      nLeft,eqvMiss _ _ ne2]
  · rw [resultAt,backE,condNZ (Checker.rootPositive (show 1 ≤ 1 by decide)),
      small (ltLit (show 1 < 3 by decide)),eqvHit _ _ (show (lit 1 : M) = O from rfl)]
    rfl
  · simp only [syntaxE,argAt,fstPair,sndPair,show rule.geometry.R = nProfile.R (M:=M) from rfl,
      nRight,eqvMiss _ _ ne2]
  · rw [resultAt,backE,condNZ (Checker.rootPositive (show 1 ≤ 3 by decide)),
      large (leLiteral (show 3 ≤ 3 by decide)),eqvHit _ _ rfl]
    rw [show F env = v from fstPair ..]

theorem times (v n l i : M) :
    numberN v n l (pairN (lit 4) i) =
      timesN v (numberN v n l (F i)) (numberN v n (S l) (G i)) := by
  have ne : (lit 4 : M) ≠ O := (ltNe (ltLit (show 1 < 4 by decide))).symm
  have ne2 := (ltNe (ltLit (M:=M) (show 2 < 4 by decide))).symm
  have le := leLiteral (M:=M) (show 2 ≤ 4 by decide)
  have e : P (P (lit 4 : M)) = lit 2 := by
    change P (P (S (S (lit 2)))) = _;rw [predS,predS]
  let env := pairN v (pairN n l)
  rw [← resultAt]
  refine Schema.output2 _ valid (j:=argAt v n l (F i))
    (k:=pairN (lit 2) (pairN (G i) env)) (a:=argAt v n (S l) (G i))
    (b:=pairN (lit 4) (pairN (numberN v n l (F i)) env)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [syntaxE,argAt,fstPair,show rule.geometry = mode from rfl,modeEq,
      small (ltLit (show 4 < 5 by decide)),nArity,large le,eqvMiss _ _ ne2];exact twoPositive
  · simp only [syntaxE,argAt,fstPair,show rule.geometry = mode from rfl,modeEq,
      small (ltLit (show 4 < 5 by decide)),nArity,large le,eqvMiss _ _ ne2];exact twoNotOne
  · simp only [argAt,env,enterE,fstPair,sndPair,e,condNZ (Checker.rootPositive (show 1 ≤ 4 by decide)),
      eqvMiss _ _ ne,eqvMiss _ _ ne2]
  · simp only [syntaxE,argAt,fstPair,sndPair,show rule.geometry.L = nProfile.L (M:=M) from rfl,
      nLeft,eqvMiss _ _ ne2]
  · rw [resultAt,backE,condNZ (Checker.rootPositive (show 1 ≤ 2 by decide)),
      small (ltLit (show 2 < 3 by decide)),eqvMiss _ _ twoNotOne]
    simp only [env,argAt,fstPair,sndPair];rfl
  · simp only [syntaxE,argAt,fstPair,sndPair,show rule.geometry.R = nProfile.R (M:=M) from rfl,
      nRight,eqvMiss _ _ ne2]
  · rw [resultAt,backE,condNZ (Checker.rootPositive (show 1 ≤ 4 by decide)),
      large (leLiteral (show 3 ≤ 4 by decide)),eqvMiss _ _ (ltNe (ltLit (show 3 < 4 by decide))).symm]
    rw [show F env = v from fstPair ..]

#print axioms succ
#print axioms plus
#print axioms times
end NumberPrint
end Aperture.PRA.Finite.Expr.Plain
