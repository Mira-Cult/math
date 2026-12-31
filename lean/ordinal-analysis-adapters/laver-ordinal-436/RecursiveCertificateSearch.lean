import ArithmeticCodingMathlib.LiteralPRSound
import NativeCertificateSearch
import PrimitiveDescent.Internal.PRDescentReviewChecker
import Mathlib.Computability.PartrecCode
import OrdinalAnalysis.EffectiveComparison

/-! Independent recursive machine for the exact search phase of
native reader selection. The machine takes raw sort count and
encoded target sequent, tests every raw proof number using the
existing numerical normalizer/checker, and returns the least hit.
This uses Mathlib's fixed partial recursive Code model. -/
namespace NativeQuery.RecursiveCertificateSearch
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch
open Aperture.Graded.PrimitiveDescent.Walk (proof sequent)
open NativeCertificateSearch
open Z3Source
open Nat.Partrec.Code
open OrdinalAnalysis
open Aperture.ComputabilityBridge
noncomputable section

def candidatePR : PR 1 :=
  eqIf (DescentReview.Q.checkAt (left (left (.proj 0)))
    (one DescentReview.Q.normProof (right (.proj 0))))
    (inc (right (left (.proj 0)))) (constant 1) .zero

theorem candidateExact (k j : Nat) (s : Seq) :
    unary candidatePR (encode (encode k (sequent s)) j)=1 ↔
      infer (Ctx.empty k) (decodedProof j)=some s := by
  unfold candidatePR
  rw [Aperture.Code.ifEq,DescentReview.Q.checkAt_ok]
  have oneE (f x : PR 1) (n : Nat) : unary (one f x) n=unary f (unary x n) := Aperture.Code.runOne _ _ _
  rw [oneE]
  simp only [Aperture.Code.leftEq,Aperture.Code.rightEq,Aperture.Code.varEq,decoded,Aperture.Code.incEq,Aperture.Code.constEq ]
  rw [DescentReview.Q.normProof_ok _ (j+1) (Nat.lt_succ_self _)]
  change (if DescentReview.Q.ans ((DescentReview.Read.parse (proof (decodedProof j))).bind
    (infer (Ctx.empty k))) = sequent s+1 then 1 else 0)=1 ↔ _
  rw [(DescentReview.Read.parse_ok _ _).2 rfl]
  cases e : infer (Ctx.empty k) (decodedProof j) with
  | none => simp [DescentReview.Q.ans,e]
  | some t => simp [DescentReview.Q.ans,e,DescentReview.Q.sameSeq]

def check (kgoal j : Nat) : Bool := unary candidatePR (encode kgoal j) == 1

theorem checkComputable : Computable₂ check := by
  have hp : Primrec₂ (fun a b => encode a b) := by
    apply (binaryPrim (Aperture.Code.pair (.proj 0) (.proj 1) : PR 2)).of_eq
    intro a b
    unfold test
    rw [Aperture.Code.runPair]
    rfl
  have hc : Primrec (fun n => unary candidatePR n) := unaryPrim candidatePR
  exact (Primrec.beq.comp (hc.comp hp) (Primrec.const 1)).to_comp

def searchPartial (kgoal : Nat) : Part Nat :=
  Nat.rfind fun j=>Part.some (check kgoal j)

theorem searchPartrec : Partrec searchPartial := by
  apply Partrec.rfind
  exact checkComputable.partrec

def machine : ComputationPresentation where
  name := "Mathlib Nat.Partrec.Code"
  accepts := fun i => (Encodable.decode (α:=Nat.Partrec.Code) i).isSome
  evaluates := fun i x y => ∃ c : Nat.Partrec.Code, Encodable.decode (α:=Nat.Partrec.Code) i=some c ∧ y ∈ eval c x

theorem machineDeterministic : Capability.Realization.ComputationDeterministic machine := by
  rintro i x y z ⟨c,hc,hy⟩ ⟨d,hd,hz⟩
  rw [hc] at hd
  cases Option.some.inj hd
  exact Part.mem_unique hy hz

theorem searchMachineExists : ∃ c : Nat.Partrec.Code, eval c=searchPartial := by
  exact exists_code.mp (Partrec.nat_iff.mp searchPartrec)

theorem leastAccepts (k j : Nat) (p : PR 2)
    (h : j ∈ searchPartial (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩))) :
    Accepts k p j ∧ ∀ i<j, ¬Accepts k p i := by
  have e := Nat.mem_rfind.mp h
  constructor
  · have h' : check (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) j = true := by simpa using e.1
    exact (candidateExact k j _).1 (beq_iff_eq.mp h')
  · intro i hi ha
    have h' : check (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) i = false := by simpa using e.2 hi
    have hc : check (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) i = true :=
      beq_iff_eq.mpr ((candidateExact k i _).2 ha)
    rw [hc] at h'; contradiction

theorem leastComplete (k : Nat) (p : PR 2)
    (h : ∃ f : Pf, infer (Ctx.empty k) f = some ⟨[],[WO (Aperture.Formula.formula p)]⟩) :
    ∃ j, j ∈ searchPartial (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) := by
  obtain ⟨j,hj⟩ := enumerated h
  apply Part.dom_iff_mem.mp
  apply Nat.rfind_dom.mpr
  refine ⟨j,?_,fun {_} _=>trivial⟩
  have e : check (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) j=true :=
    beq_iff_eq.mpr ((candidateExact k j _).2 hj)
  simpa using e

theorem searchFromExact (k : Nat) (p : PR 2) (h : ∃ j, Accepts k p j)
    (j : Nat) (hj : Accepts k p j) (least : ∀ i<j, ¬Accepts k p i)
    (i : Nat) (hi : i≤j) (bound : i≤Classical.choose h) :
    (searchFrom k p h i bound).val=decodedProof j := by
  have hbound : j≤Classical.choose h := by
    by_contra! e
    exact least _ e (Classical.choose_spec h)
  have aux (d : Nat) : ∀ (i : Nat) (hi : i≤Classical.choose h), i+d=j →
      (searchFrom k p h i hi).val=decodedProof j := by
    induction d with
    | zero =>
      intro i hi e
      have eq : i=j := by omega
      subst i
      rw [searchFrom]
      simp [hj]
    | succ d ih =>
      intro i hi e
      have no : ¬Accepts k p i := least _ (by omega)
      rw [searchFrom]
      simp only [dite_eq_right no]
      exact ih (i+1) (by omega) (by omega)
  exact aux (j-i) i bound (by omega)

theorem exactSearchProof {k : Nat} {p : PR 2}
    (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (Aperture.Formula.formula p)]⟩)
    {j : Nat} (hj : j ∈ searchPartial (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩))) :
    (search k p h).proof=decodedProof j := by
  obtain ⟨ha,hmin⟩ := leastAccepts k j p hj
  unfold search
  exact searchFromExact k p (enumerated h) j ha hmin 0 (Nat.zero_le _) (Nat.zero_le _)

theorem exactMachineSearch :
    ∃ i : Nat, machine.accepts i=true ∧
      ∀ (k : Nat) (p : PR 2) (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (Aperture.Formula.formula p)]⟩),
      ∃ j : Nat, machine.evaluates i (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) j ∧
        (search k p h).proof=decodedProof j := by
  obtain ⟨c,hc⟩ := searchMachineExists
  refine ⟨Encodable.encode c,by simp [machine],?_⟩
  intro k p h
  obtain ⟨j,hj⟩ := leastComplete k p h
  exact ⟨j,⟨c,by simp,by rw [hc];exact hj⟩,exactSearchProof h hj⟩

#print axioms searchFromExact
#print axioms exactSearchProof
#print axioms exactMachineSearch
#print axioms candidateExact
#print axioms searchMachineExists
#print axioms leastAccepts
#print axioms leastComplete
end
end NativeQuery.RecursiveCertificateSearch
