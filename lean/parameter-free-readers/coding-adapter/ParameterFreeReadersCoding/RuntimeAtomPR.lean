import ParameterFreeReadersCoding.CandidateTruth
import ParameterFreeReadersCoding.RelativePathArithmetic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric

/-- Encode a finite list of literal PR arguments using the very same
packed-word representation as runtime configurations. -/
def packPRList {n : Nat} : List (PR n)→PR n
  | []=>.zero
  | p::ps=>inc (pair p (packPRList ps))

theorem packPRListExact {n : Nat} (ps : List (PR n)) (v : Fin n→Nat) :
    (packPRList ps).eval v=pack (ps.map (fun p=>p.eval v)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [packPRList,List.map_cons]
    rw [runInc]
    rw [runPair,ih]
    rfl

def argPR (n i : Nat) : PR n := if h:i<n then .proj ⟨i,h⟩ else .zero

theorem argPRExact (xs : List Nat) (i : Nat) :
    (argPR xs.length i).eval (fun j=>xs[j.val]?.getD 0)=xs[i]?.getD 0 := by
  unfold argPR
  split
  · rfl
  · simp [PR.eval,List.getElem?_eq_none (by omega : xs.length≤i)]

def eqBit {n : Nat} (p q : PR n) : PR n := eqIf p q (Aperture.Code.constant 1) .zero
def ltBit {n : Nat} (p q : PR n) : PR n := ltIf p q (Aperture.Code.constant 1) .zero
def andBit {n : Nat} (p q : PR n) : PR n := chooseZero p .zero q

theorem eqBitExact {n : Nat} (p q : PR n) (v : Fin n→Nat) : (eqBit p q).eval v=if p.eval v=q.eval v then 1 else 0 := by
  simp [eqBit,runEq,runConstant,PR.eval]

theorem ltBitExact {n : Nat} (p q : PR n) (v : Fin n→Nat) : (ltBit p q).eval v=if p.eval v<q.eval v then 1 else 0 := by
  simp [ltBit,runLt,runConstant,PR.eval]

def atPR {n : Nat} (p : PR n) (i : Nat) : PR n := two ND.pathLookupPR p (Aperture.Code.constant i)
theorem atPRExact {n : Nat} (p : PR n) (i : Nat) (v : Fin n→Nat) :
    (atPR p i).eval v=((unpack (p.eval v))[i]?).getD 0 := by
  unfold atPR
  rw [runTwo,runConstant,ND.pathLookupAny]

/-- Every direct runtime atom at its fixed arity is a literal PR
predicate, including the application's actual PR3 dispatcher. -/
def runtimeExtraPR (history : PR 2) (p : PR 3) (s n : Nat) : PR n :=
  let a:=argPR n 0
  let b:=argPR n 1
  let c:=argPR n 2
  let d:=argPR n 3
  let e:=argPR n 4
  let f:=argPR n 5
  let lit:=Aperture.Code.constant (n:=n)
  match s with
  | 0=>if n=2 then two history a b else .zero
  | 1=>if n=1 then eqBit a (packPRList [lit 0,atPR a 1]) else .zero
  | 3=>if n=1 then eqBit a (packPRList [lit 1,atPR a 1,atPR a 2]) else .zero
  | 5=>if n=1 then eqBit a (packPRList [lit 2,atPR a 1,atPR a 2]) else .zero
  | 7=>if n=3 then eqBit c (packPRList [lit 1,a,b]) else .zero
  | 9=>if n=4 then eqBit d (packPRList [lit 2,a,b,c]) else .zero
  | 11=>if n=4 then eqBit d (packPRList [lit 0,a,b,c]) else .zero
  | 13=>if n=3 then eqBit c (packPRList [lit 0,atPR a 1,atPR a 2,b]) else .zero
  | 15=>if n=3 then eqBit (two (runtimePR p) b c) (inc a) else .zero
  | 17=>if n=2 then ltBit a b else .zero
  | 19=>if n=2 then eqBit a b else .zero
  | 21=>if n=2 then andBit (eqBit b (packPRList [lit 1,atPR b 1,a])) (eqBit (atPR b 1) (packPRList [lit 0,atPR (atPR b 1) 1])) else .zero
  | 23=>if n=6 then eqBit f (packPRList [lit 3,a,b,c,d,e]) else .zero
  | _=>.zero

#print axioms packPRListExact
#print axioms atPRExact
end ParameterFreeReaders.Buchholz.ID.Candidates
