import StockSponsorSourceRoofData

/-! Underlying primitive arithmetic step for the genuine original lexical
scope. It does not inspect proof material or reconstruct live roles. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceRoofPR
open Z3Source RichGentzen
open StockSponsor.Static
open StockSponsorSourceRoofStep (State sort after)
open Aperture.Bridge (PR)
open Aperture.Code
open Aperture.Batch (encode decode decoded)
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRBounds (testTag testTagRun srcField fieldRunSource packVec)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec)

abbrev PushIn := SortTy × Scope × Nat

def pushed (x : PushIn) : Scope × Nat :=
  (x.2.1.hold x.1 (.p x.1.level x.2.2),x.2.2+1)

def pushRep : Rep (code : PushIn → Nat) pushed := by
  let I := Rep.ofInput (id : PushIn → PushIn)
  let j := I.first
  let l := I.second.first
  let n := I.second.second
  exact (l.Scope_hold j (j.level.E_p n)).pair (n.sum (Rep.K 1))

def proofWord : PR 1 := first
def fieldsWord : PR 1 := one second second
def openWord : PR 1 := one pushRep.out.pr (pair (srcField proofWord 0) fieldsWord)

def afterPR : PR 1 :=
  testTag proofWord 20 openWord (testTag proofWord 22 openWord fieldsWord)

theorem after_run (n : Nat) :
    unary afterPR n =
      let z := decode n
      let t := decode (z.1-1)
      let K := (decode z.2).2
      if t.1 = 20 ∨ t.1 = 22 then unary pushRep.out.pr (encode (inspectWord t.2 0) K)
      else K := by
  have F : first.eval (Aperture.Bridge.cons n Fin.elim0) = (decode n).1 := runFirst n
  have G : second.eval (Aperture.Bridge.cons n Fin.elim0) = (decode n).2 := runSecond n
  unfold unary afterPR
  simp only [testTagRun,proofWord,fieldsWord,openWord,runOne,runPair,runSecond,fieldRunSource,F,G]
  let t := decode ((decode n).1-1)
  by_cases e : t.1 = 20
  · simp [show (decode ((decode n).1-1)).1 = 20 from e] <;> rfl
  · by_cases f : t.1 = 22
    · simp [show (decode ((decode n).1-1)).1 = 22 from f] <;> rfl
    · simp only [show (decode ((decode n).1-1)).1 ≠ 20 from e,
        show (decode ((decode n).1-1)).1 ≠ 22 from f,false_or,ite_false]

theorem after_exact (x : State) : unary afterPR (code x) = code (after x) := by
  rw [after_run]
  rcases x with ⟨p,c,L,n⟩
  simp only [pair_code,decoded]
  change (if (decode (SourceCodes.proof p-1)).1 = 20 ∨ (decode (SourceCodes.proof p-1)).1 = 22 then
      unary pushRep.out.pr (encode (inspectWord (decode (SourceCodes.proof p-1)).2 0) (code (L,n)))
    else code (L,n)) = _
  cases p with
  | allR s a q p =>
    rw [SourceCodes.proof,SourceCodes.decodeNode]
    simp only [true_or,ite_true,packVec,inspectVec]
    exact pushRep.out.run (s,L,n)
  | exL s a q p =>
    rw [SourceCodes.proof,SourceCodes.decodeNode]
    simp only [or_true,ite_true,packVec,inspectVec]
    exact pushRep.out.run (s,L,n)
  | _ => simp [after,sort,SourceCodes.proof,SourceCodes.decodeNode]

#print axioms after_exact
end StockSponsorSourceRoofPR
