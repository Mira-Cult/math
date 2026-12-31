import TreeOrdinalInterpretation
import WellFoundedRanks.OrdinalOperations
import ContinuationOrdinal
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
namespace OrdinalAnalysis.OrbitRank
open Ordinal
open Aperture.Tree (O partialSum orbitSum)
open NativeQuery.TreeOrdinalInterpretation (rank)

theorem rankAdd (a b : O) : rank (Aperture.Tree.add a b)=rank a+rank b := by
  induction b with
  | leaf=>simp [Aperture.Tree.add,rank]
  | node f ih=>
    simp only [Aperture.Tree.add,rank,ih]
    simp only [add_assoc]
    rw [Ordinal.add_iSup]

theorem rankOne : rank Aperture.Tree.one=1 := by simp [Aperture.Tree.one,rank]

theorem rankPartialSucc (f : Nat→O) (n : Nat) :
    rank (partialSum f (n+1))=rank (partialSum f n)+(rank (f n)+1) := by
  rw [partialSum,rankAdd,rankAdd,rankOne]

theorem partialUpper (f : Nat→O) (a : Ordinal.{0})
    (h : ∀ n,rank (f n)+1≤a) (n : Nat) :
    rank (partialSum f n)≤a*n := by
  induction n with
  | zero=>simp [partialSum,rank]
  | succ n ih =>
    rw [rankPartialSucc,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih (h n)

theorem partialLower (f : Nat→O) (a : Ordinal.{0}) (s : Nat)
    (h : ∀ i,s ≤ i → rank (f i)+1=a) (n : Nat) :
    a*n≤rank (partialSum f (s+n)) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    change a*(↑(n+1):Ordinal.{0})≤rank (partialSum f ((s+n)+1))
    rw [rankPartialSucc,h (s+n) (by omega),Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih le_rfl

theorem eventualOrbit (f : Nat→O) {a : Ordinal.{0}} (ha:1≤a)
    (hu : ∀ n,rank (f n)+1≤a) (s : Nat)
    (hl : ∀ i,s ≤ i → rank (f i)+1=a) :
    rank (orbitSum f)=a*Ordinal.omega0 := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    have h : rank (partialSum f n)+1≤a*(n+1) := by
      rw [mul_add,mul_one]
      exact add_le_add (partialUpper f a hu n) ha
    apply le_trans h
    rw [←Ordinal.iSup_mul_natCast]
    simpa only [Nat.cast_succ] using Ordinal.le_iSup (fun n : Nat=>a*n) (n+1)
  · rw [←Ordinal.iSup_mul_natCast]
    apply Ordinal.iSup_le
    intro n
    exact le_trans (partialLower f a s hl n)
      (le_trans (le_of_lt (lt_add_one _)) (Ordinal.le_iSup (fun i=>rank (partialSum f i)+1) (s+n)))

def omegaTree : O := orbitSum (fun _=>.leaf)
theorem omegaTreeRank : rank omegaTree=Ordinal.omega0 := by
  have h:=eventualOrbit (fun _=>.leaf) (a:=1) le_rfl (fun _=>by simp [rank]) 0 (fun _ _=>by simp [rank])
  simpa [omegaTree] using h

def repeatOrbit (t : O) : O := orbitSum (fun _=>Aperture.Tree.add t Aperture.Tree.one)
theorem repeatOrbitRank (t : O) :
    rank (repeatOrbit t)=(rank t+2)*Ordinal.omega0 := by
  apply eventualOrbit _ (s:=0)
  · have h12 : (1:Ordinal.{0})≤2 := by rw [←(OrdinalAnalysis.Continuation.ReturnTree.oneAddOne)]; exact le_of_lt (lt_add_one _)
    exact h12.trans le_add_self
  · intro n
    rw [rankAdd,rankOne,add_assoc]
    rw [OrdinalAnalysis.Continuation.ReturnTree.oneAddOne]
  · intro i hi
    rw [rankAdd,rankOne,add_assoc]
    rw [OrdinalAnalysis.Continuation.ReturnTree.oneAddOne]


open OrdinalAnalysis.Continuation.ReturnTree (haltSeen haltSeenExact haltSeenPrim)
open Nat.Partrec (Code)
def haltOrbit (c : Code) (t : O) : O :=
  orbitSum (fun i=>if haltSeen c i then t else .leaf)

theorem haltOrbitNone (c : Code) (t : O) (h : ¬(c.eval 0).Dom) :
    rank (haltOrbit c t)=Ordinal.omega0 := by
  have hh : ∀ n,haltSeen c n=false := by
    intro n
    cases h' : haltSeen c n with
    | false=>rfl
    | true=>exact False.elim (h ((haltSeenExact c).mp ⟨n,h'⟩))
  have e : (fun i=>if haltSeen c i then t else .leaf)=(fun _=>.leaf) := by
    funext n; simp [hh]
  rw [haltOrbit,e]
  exact omegaTreeRank

theorem haltOrbitSome (c : Code) (t : O) (h : (c.eval 0).Dom) :
    rank (haltOrbit c t)=(rank t+1)*Ordinal.omega0 := by
  obtain ⟨s,hs⟩:=(haltSeenExact c).mpr h
  have hr : (1:Ordinal.{0})≤rank t+1:=le_add_self
  apply eventualOrbit _ hr (s:=s)
  · intro n
    cases e:haltSeen c n <;> simp [rank,hr]
  · intro n hn
    have e : haltSeen c n=true:=by
      obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp hs
      exact Option.isSome_iff_exists.mpr ⟨z,Nat.Partrec.Code.evaln_mono hn hz⟩
    simp [e]

theorem omegaOneMulOmega : ((Ordinal.omega0:Ordinal.{0})+1)*Ordinal.omega0=Ordinal.omega0*Ordinal.omega0 := by
  apply le_antisymm
  · have h : Ordinal.omega0+1≤Ordinal.omega0*2 := by
      rw [←OrdinalAnalysis.Continuation.ReturnTree.oneAddOne,mul_add,mul_one]
      exact add_le_add le_rfl (by simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).le)
    have e : (Ordinal.omega0*2)*Ordinal.omega0=Ordinal.omega0*Ordinal.omega0 := by
      rw [mul_assoc,show (2:Ordinal.{0})*Ordinal.omega0=Ordinal.omega0 from by
        simpa using Ordinal.natCast_mul_omega0 (n:=2) (by decide)]
    exact (mul_le_mul' h le_rfl).trans e.le
  · exact mul_le_mul' (le_of_lt (lt_add_one _)) le_rfl

theorem noComputableOrbitEquality :
    ¬ComputablePred (fun c : Code=>rank (haltOrbit c omegaTree)=rank omegaTree) := by
  intro h
  apply ComputablePred.halting_problem 0
  apply (h.not).of_eq
  intro c
  rw [omegaTreeRank]
  constructor
  · intro he
    by_contra hn
    exact he (haltOrbitNone c omegaTree hn)
  · intro hc
    rw [haltOrbitSome c omegaTree hc,omegaTreeRank,omegaOneMulOmega]
    exact ne_of_gt (by
      have e : (Ordinal.omega0:Ordinal.{0})*1<Ordinal.omega0*Ordinal.omega0 :=
        mul_lt_mul_of_pos_left (by simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1) Ordinal.omega0_pos
      simp at e ⊢)

/-- Extensional majorants are impossible whenever the expression syntax
effectively implements the two orbit outcomes. The premise is about the
actual numerical compiler on expression codes, not an oracle computing
ordinal values. -/
theorem noExtensionalMajorant {E : Type} (v : E→Ordinal.{0}) (ceiling : Ordinal.{0})
    (cofinal : ∀ a<ceiling,∃ t,a<v t)
    (W : E) (V : E→E) (H : Code→E→E)
    (_hW : v W=Ordinal.omega0) (hV : ∀ t,v t≤v (V t))
    (hH₁ : ∀ c t,(c.eval 0).Dom → v (H c t)=v (V t))
    (hH₀ : ∀ c t,¬(c.eval 0).Dom → v (H c t)=v W)
    (m : E→Nat) (out : Nat→Ordinal.{0})
    (comparison : Nat→Nat→Bool) (hc : Computable₂ comparison)
    (validEq : ∀ t u,comparison (m t) (m u)=true ↔ out (m t)=out (m u))
    (mComp : ∀ t,Computable (fun c=>m (H c t)))
    (major : ∀ t,v t≤out (m t) ∧ out (m t)<ceiling)
    (extensional : ∀ t u,v t=v u → out (m t)=out (m u)) : False := by
  classical
  have eql (t : E) : out (m (V t))=out (m W) := by
    by_contra hn
    let test (c : Code) := comparison (m (H c t)) (m W)
    have ht : Computable test := hc.comp (mComp t) (Computable.const _)
    apply ComputablePred.halting_problem 0
    have htest : ComputablePred (fun c=>test c=true) := ComputablePred.computable_iff.mpr ⟨test,ht,rfl⟩
    apply htest.not.of_eq
    intro c
    change (¬comparison (m (H c t)) (m W)=true) ↔ _
    rw [validEq]
    by_cases he : (c.eval 0).Dom
    · have e := extensional (H c t) (V t) (hH₁ c t he)
      rw [e]
      simp [hn,he]
    · have e := extensional (H c t) W (hH₀ c t he)
      rw [e]
      simp [he]
  obtain ⟨t,ht⟩:=cofinal (out (m W)) (major W).2
  exact ht.not_ge ((hV t).trans ((major (V t)).1.trans (eql t).le))


theorem rankMultiple (t : O) (n : Nat) :
    rank (Aperture.Tree.multiple t n)=rank t*(n:Ordinal.{0}) := by
  induction n with
  | zero=>simp [Aperture.Tree.multiple,rank]
  | succ n ih=>
    rw [Aperture.Tree.multiple,rankAdd,ih,Nat.cast_succ,mul_add,mul_one]

theorem rankOmegaPower (d : Nat→Nat×Nat) (onto : ∀ i j,∃ k,d k=(i,j)) (t : O) :
    rank (Aperture.Tree.powω d t)=(Ordinal.omega0:Ordinal.{0})^(rank t) := by
  have hω : (1:Ordinal.{0})<Ordinal.omega0:=by simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1
  induction t with
  | leaf=>simp [Aperture.Tree.powω,rank,rankOne]
  | node f ih =>
    change (⨆ k,rank (Aperture.Tree.multiple (Aperture.Tree.powω d (f (d k).1)) (d k).2)+1)=_
    simp only [rankMultiple,ih,rank]
    rw [(Ordinal.isNormal_opow hω).leftOrdContinuous.map_ciSup bddAbove_of_small]
    simp only [Ordinal.opow_add_one]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro k
      let a := (Ordinal.omega0:Ordinal.{0})^(rank (f (d k).1))
      have ha : 1≤a := by
        rw [←zero_add (1:Ordinal.{0}),←Order.succ_eq_add_one,Order.succ_le_iff]
        exact Ordinal.opow_pos _ Ordinal.omega0_pos
      have h : a*(d k).2+1≤a*((d k).2+1) := by rw [mul_add,mul_one]; exact add_le_add le_rfl ha
      have h' : a*((d k).2+1)≤a*Ordinal.omega0 := by
        apply mul_le_mul' le_rfl
        rw [←Nat.cast_succ]
        exact (Ordinal.natCast_lt_omega0 _).le
      exact h.trans (h'.trans (Ordinal.le_iSup (fun i=>(Ordinal.omega0:Ordinal.{0})^(rank (f i))*Ordinal.omega0) (d k).1))
    · apply Ordinal.iSup_le
      intro i
      rw [←Ordinal.iSup_mul_natCast]
      apply Ordinal.iSup_le
      intro j
      obtain ⟨k,hk⟩:=onto i j
      have e := Ordinal.le_iSup (fun k=>(Ordinal.omega0:Ordinal.{0})^(rank (f (d k).1))*(d k).2+1) k
      rw [hk] at e
      exact (le_of_lt (lt_add_one _)).trans e

theorem fairOrdinalExact (decode : Nat→Nat×Nat) (onto : ∀ j k,∃ i,decode i=(j,k))
    (schedule : Nat→Nat) (fair : ∀ j n,∃ i,n ≤ i ∧ schedule i=j) (t : O) :
    rank (Aperture.Tree.fairTranslate schedule t)=(Ordinal.omega0:Ordinal.{0})^rank t := by
  obtain ⟨h,k⟩:=Aperture.Tree.fairTranslate_exact decode onto schedule fair t
  rw [←rankOmegaPower decode onto t]
  exact le_antisymm (NativeQuery.TreeOrdinalInterpretation.mono h) (NativeQuery.TreeOrdinalInterpretation.mono k)

#print axioms fairOrdinalExact
#print axioms haltOrbitSome
#print axioms noComputableOrbitEquality
#print axioms noExtensionalMajorant
#print axioms rankAdd
#print axioms eventualOrbit
#print axioms repeatOrbitRank
end OrdinalAnalysis.OrbitRank
