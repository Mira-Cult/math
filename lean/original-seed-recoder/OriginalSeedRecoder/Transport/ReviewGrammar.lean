import OriginalSeedRecoder.Transport.ReviewTags

/-! Exact parent and child shape of accepted stock proofs. The map
    on a payload sees only that payload, not its siblings or any trace. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def normF (x : M) := at1 Q.normForm x
def normT (x : M) := at1 (Q.normTerm arg) x
def normL (x : M) := at1 (Q.normList arg) x
def normS (x : M) := pairN (normL (F x)) (normL (G x))
def normA (x : M) := Exec.less x (lit 5) x (lit 5)

@[pra_eval] theorem termE (x : E) (v : Fin 1 → M) :
    eval (Q.normTerm x) v = normT (eval x v) := by
  simp only [normT,at1,Q.normTerm,pra_eval]

@[pra_eval] theorem listE (x : E) (v : Fin 1 → M) :
    eval (Q.normList x) v = normL (eval x v) := by
  simp only [normL,at1,Q.normList,Q.ListFold.read,pra_eval]

@[pra_eval] theorem seqE (x : E) (v : Fin 1 → M) :
    eval (Q.normSeq x) v = normS (eval x v) := by
  simp only [normS,Q.normSeq,pra_eval]

@[pra_eval] theorem axE (x : E) (v : Fin 1 → M) :
    eval (Q.normAx x) v = normA (eval x v) := by
  rw [Q.normAx,Exec.lessE,constE];rfl

theorem formE (x : E) (v : Fin 1 → M) :
    eval (Q.normalized x) v = normF (eval x v) := by
  rw [Q.normalized,viaN];rfl

def dataN (t : Nat) (d : M) : M :=
  let s := F d
  let a := F (G d)
  let b := G (G d)
  match t with
  | 1 | 3 | 4 | 9 | 14 | 15 | 18 | 19 | 26 => normF d
  | 7 | 8 | 25 => d
  | 20 | 22 => pairN s (pairN (normF a) (normT b))
  | 21 | 23 => pairN s (pairN (normF a) (normS b))
  | 24 => pairN s (normF (G d))
  | 27 => pairN s (normT (G d))
  | 28 => pairN s (pairN (normT a) (pairN (normT (F b)) (normF (G b))))
  | 29 => normA d
  | _ => Z

def rawP : E := left (right (right (left arg)))
def rawQ : E := right (right (right (left arg)))
def rawD : E := left (right (left arg))

theorem arm (t : Nat) (a : 1 ≤ t) (b : t ≤ 29) (m : M) :
    at1 (Q.pfArm t) m = nodeN (lit t) (dataN t (at1 rawD m))
      (if 3 ≤ t ∧ t < 24 then at1 (Q.backAt rawP) m else Z)
      (if Walk.Binary t then at1 (Q.backAt rawQ) m else Z) := by
  have e : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Q.pfArm,at1,dataN,rawD,rawP,rawQ,nodeN,formE,pairE,
      leftN,rightN,constE,termE,seqE,axE]
    rfl

theorem pfStep {t : Nat} (a : 1 ≤ t) (b : t ≤ 29) (d p q : M) :
    at1 Q.normProof (nodeN (lit t) d p q) =
      nodeN (lit t) (dataN t d)
        (if 3 ≤ t ∧ t < 24 then at1 Q.normProof p else Z)
        (if Walk.Binary t then at1 Q.normProof q else Z) := by
  let n := nodeN (lit t) d p q
  let m := frame Q.pfStep n
  have j : at1 tagP m = lit t := by simp only [m,n,tagEq,nodeN,fstPair]
  have u : at1 rawD m = d := by simp only [m,n,at1,rawD,pra_eval,frameF,nodeN]
  have v : at1 rawP m = p := by simp only [m,n,at1,rawP,pra_eval,frameF,nodeN]
  have w : at1 rawQ m = q := by simp only [m,n,at1,rawQ,pra_eval,frameF,nodeN]
  obtain ⟨i,k⟩ := nested a d p q
  have l := back Q.pfStep rawP n (by rw [show at1 rawP (frame Q.pfStep n) = p from v];exact i)
  have r := back Q.pfStep rawQ n (by rw [show at1 rawQ (frame Q.pfStep n) = q from w];exact k)
  have e := (current Q.pfStep n).trans ((picked (f:=Q.pfArm) (b:=constant 3) j b).trans (arm t a b m))
  rw [u,show at1 (Q.backAt rawP) m = _ from l,show at1 (Q.backAt rawQ) m = _ from r] at e
  simp only [m] at v w
  rw [v,w] at e;exact e

theorem pairEq (a b c d : M) : pairN a b = pairN c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have l := congrArg F h
    have r := congrArg G h
    rw [fstPair,fstPair] at l
    rw [sndPair,sndPair] at r
    exact ⟨l,r⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem shape {t : Nat} (a : 1 ≤ t) (b : t ≤ 29) (d p q : M) :
    recognized (nodeN (lit t) d p q) ↔ dataN t d = d ∧
      (if 3 ≤ t ∧ t < 24 then recognized p else Z = p) ∧
      (if Walk.Binary t then recognized q else Z = q) := by
  rw [recognized,pfStep a b,nodeN,nodeN,pairEq,pairEq,pairEq,and_iff_right rfl]
  by_cases i : 3 ≤ t ∧ t < 24 <;> by_cases j : Walk.Binary t <;>
    simp only [i,j,true_and,ite_false,ite_true,recognized]

#print axioms pfStep
#print axioms shape
end Aperture.PRA.Finite.Checker
