import AddressedCPSCheckSound
import NativeChronologicalRuntime
import NativeCompiledReaderClosed

/-! Literal executable proof-to-chronological-reader correctness for
every accepted original Stock WO derivation. The source correctness,
CPS translation, selected oracle operations and final fill are composed
without a hypothetical external semantic oracle. -/
namespace NativeQuery.NativeProofReaderRuntime
open NativeLongAsk NativeLazyReceipt NativeStreamTrace NativeAnnotationErasure
open NativeCPSRuntime NativeSelectedSemantics AddressedCPSLogicalRelation
open NativeChronologicalOracle NativeChronologicalRuntime AddressedCPSCheckSound
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Run initial)
open Aperture.Tier.Source.Target (Input)
open Aperture.Bridge Aperture.KB
open Aperture.Pure.Online (saved)
open AddressedTypeTranslation NativeTypedBuilders

def oracleEnv (g : Nat) (p : PR 2) : Nat → Term :=
  extend (oracle (g:=g) (κ:=[]) (Γ:=[]) p).term Term.var

def defaultDict : Aperture.Tier.Dict Candidate := fun j _ => defaultObj j

theorem oracleFits (g : Nat) (p : PR 2) (r : Nat → Nat) :
    Fits g r (State p r) (Failure p r) defaultDict [.arr .ground .ground] initial (oracleEnv g p) := by
  intro i a ha
  cases i with
  | succ i => simp at ha
  | zero =>
    have e : a = .arr .ground .ground := (Option.some.inj ha).symm
    subst a
    refine ⟨.lam _ _,?_⟩
    intro d v hv hr
    obtain ⟨n,rfl,hn⟩ := hr
    exact PendingExec.map (oracleRun (g:=g) (κ:=[]) (Γ:=[]) p r hn)
      (fun _ h => ⟨.num (r n),Run.read,⟨r n,rfl,h⟩⟩)

theorem initialState (p : PR 2) (r : Nat → Nat) :
    State p r 0 (NativeLongAsk.numeral 0) := by
  refine ⟨fun n hn => (Nat.not_lt_zero _ hn).elim,?_⟩
  change ShapeNumValue (saved (replyPrefix r 0)) (NativeLongAsk.numeral 0)
  have he : saved (replyPrefix r 0) = 0 := rfl
  rw [he]
  exact (canonicalNumValue 0).shapeRep

theorem failureShape {p r j u v} (h : Failure p r j u) (e : shape v = shape u) :
    Failure p r j v := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.congr e⟩

/-- First incorrect chronological comparison is reached for *every*
stream.  Only the original accepted source proof is an input. -/
theorem proofReaderFailure {n : Nat} (i : Input n) (r : Nat → Nat) :
    ∃ j u, Trace r 0 (proofReader i).term j u ∧ Failure i.code r j u := by
  let g := n-2
  let O := (oracle (g:=g) (κ:=[]) (Γ:=[]) i.code).term
  let K := (finalK (g:=g) (κ:=[]) (Γ:=[]) i.code).term
  let m := (AddressedCPSCompiler.compiledSource i).term.sub (oracleEnv g i.code)
  have hO : Value O := .lam _ _
  have hK : Value K := .lam _ _
  have hc : Comp r (State i.code r) (Failure i.code r)
      (Meaning g r (State i.code r) (Failure i.code r) defaultDict .ground)
      (.run (Aperture.Tier.Source.Target.oracle i).term initial) m :=
    (checkSound (NativeQuery.AddressedGradePrune.gradeRestricted i).typed [] defaultDict initial
      (oracleEnv g i.code) (oracleFits g i.code r)).1
  have hs := initialState i.code r
  have ht : RunsTo r 0 (proofReader i).term 0 (applyC m (NativeLongAsk.numeral 0) K) := by
    let t := (AddressedCPSCompiler.compiledSource i).term
    let a := Ty.arr CN (M CN)
    have hb := appLeft (appLeft (betaTrace (r:=r) (i:=0) (a:=a) (b:=t) hO)
      (NativeLongAsk.numeral 0)) K
    exact ⟨_,hb,rfl⟩
  obtain ⟨j,hj⟩ := hc 0 (NativeLongAsk.numeral 0) K (.gen _ _) hK hs
  have finish : ∃ j u, Failure i.code r j u ∧ RunsTo r 0 (proofReader i).term j u := by
    rcases hj with ⟨v,s,⟨V,ev,hV,d,hd,k,he,hNum⟩,hState,hj⟩ | ⟨u,hu,hj⟩
    · subst d
      have hbad := Aperture.Tier.Source.Target.correct i r k hd
      have hv : Pending (ShapeNumValue k) v := ⟨V,ev,hV,hNum⟩
      obtain ⟨l,u,hf,hl⟩ := finalKFailure (g:=g) (κ:=[]) (Γ:=[]) i.code r j k hv hState hbad
      exact ⟨l,u,hf,ht.trans (hj.trans hl)⟩
    · exact ⟨j,u,hu,ht.trans hj⟩
  obtain ⟨l,u,hu,h⟩ := finish
  obtain ⟨w,hw,ew⟩ := h
  exact ⟨l,w,hw,failureShape hu ew⟩

theorem proofReaderTerminal {n : Nat} (i : Input n) (r : Nat → Nat) :
    ∃ j u, Trace r 0 (proofReader i).term j u ∧
      2≤j ∧ PrefixOK i.code r (j-1) ∧
      test i.code (r (j-1)) (r (j-2)) ≠ 1 ∧ ShapeNumValue (j-2) u := by
  obtain ⟨j,v,h,hf⟩ := proofReaderFailure i r
  obtain ⟨u,hu,hNum⟩ := hf.2.2.2.reduce
  exact ⟨j,u,traceTrans h (fromSilent hu),hf.1,hf.2.1,hf.2.2.1,hNum⟩

#print axioms oracleFits
#print axioms proofReaderFailure
#print axioms proofReaderTerminal
end NativeQuery.NativeProofReaderRuntime
