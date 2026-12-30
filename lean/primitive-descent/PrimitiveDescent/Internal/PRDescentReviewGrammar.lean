import PrimitiveDescent.Internal.PRDescentReviewSpine

/-! A PR classifier for raw tree codes, not just for well-formed inputs. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

def pfArm (j : Nat) : E :=
  let u := right (left arg)
  let d := left u
  let p := backAt (left (right u))
  let q := backAt (right (right u))
  let s := left d
  let a := left (right d)
  let b := right (right d)
  let z : E := constant 0
  let mk := fun r i k : E => pair (constant j) (pair r (pair i k))
  let withSort := fun m : E => pair s (pair (normalized a) m)
  match j with
  | 1 | 26 => mk (normalized d) z z
  | 2 => mk z z z
  | 3 | 4 | 14 | 15 | 18 | 19 => mk (normalized d) p z
  | 5 | 6 | 10 | 11 | 13 => mk z p z
  | 7 | 8 => mk d p z
  | 9 => mk (normalized d) p q
  | 12 | 16 | 17 => mk z p q
  | 20 | 22 => mk (withSort (normTerm b)) p z
  | 21 | 23 => mk (withSort (normSeq b)) p z
  | 24 => mk (pair s (normalized (right d))) z z
  | 25 => mk d z z
  | 27 => mk (pair s (normTerm (right d))) z z
  | 28 => mk (pair s (pair (normTerm a) (pair (normTerm (left b)) (normalized (right b))))) z z
  | 29 => mk (normAx d) z z
  | _ => constant 3

def pfStep := select (left (left arg)) 29 pfArm (constant 3)
def normProof := course pfStep

theorem normProof_ok (x k : Nat) (h : x < k) :
    unary normProof x = proof (Read.getPf k x) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,a,rfl⟩ := splitN x
    obtain ⟨d,r,rfl⟩ := splitN a
    obtain ⟨p,q,rfl⟩ := splitN r
    unfold normProof at ih ⊢
    rw [current,Read.getPf]
    rw (config := {occs:=.pos [1]}) [pfStep]
    have key : unary (left (left arg)) (frame pfStep (node t d p q)) = t := by
      simp only [node,clock_code]
    have recL (lo : 0 < t) :
        unary (backAt (left (right (right (left arg))))) (frame pfStep (node t d p q)) =
        proof (Read.getPf k p) := by
      unfold node
      rw [readBack (i:=p) (by simp only [clock_code]) (by grind),ih _ (by grind)]
    have recR (lo : 0 < t) :
        unary (backAt (right (right (right (left arg))))) (frame pfStep (node t d p q)) =
        proof (Read.getPf k q) := by
      unfold node
      rw [readBack (i:=q) (by simp only [clock_code]) (by grind),ih _ (by grind)]
    unfold node at key recL recR
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | rw [select_ok key (by decide)] | rw [select_bad (by rw [key];omega)]
    all_goals simp (config:={decide:=true}) only
      [proof,pfArm,node,SortTy.level_ofLevel,clock_code,recL,recR] <;> rfl

/-- Canonicity at the raw code, independent of the proof checker. -/
def canonical (x : E) := eqIf (via normProof x) x (constant 1) (constant 0)

theorem canonical_ok (x : E) (z : Nat) :
    unary (canonical x) z = 1 ↔ ∃ p, proof p = unary x z := by
  rw [canonical,Aperture.Code.ifEq,oneE,normProof_ok _ (_+1) (Nat.lt_succ_self _)]
  simp only [constEq]
  split
  · exact iff_of_true rfl ⟨_,by assumption⟩
  · rename_i h
    refine iff_of_false (by decide) ?_
    rintro ⟨p,v⟩
    rw [← v,Read.pf_ok p _ (Nat.lt_succ_self _)] at h
    contradiction

#print axioms normProof_ok
#print axioms canonical_ok
end DescentReview.Q
