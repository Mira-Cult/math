import NativeRawScopeComputable
import NativeQueryComputability.RawSyntaxTasks

namespace NativeQuery.NativeRawTypePlugComputable
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxShiftMachine NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable
attribute [local irreducible] syntaxFlagPR taskAccept

def tyFlag := flagWith (syntaxFlagPR .ty)
theorem tyFlagPrim : Primrec tyFlag := flagWithPR _
theorem tyFlagExact (n : Nat) : tyFlag n=true ↔ ∃ a : Ty, tyCode a=n := by
  rw [tyFlag,flagWith,beq_iff_eq,actualSyntaxFlagExact]
  change (decTy (treeDecode n)).isSome=true ↔ _
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a,by rw [tyCode,encTy_of_dec ha,treeDecode_inverse]⟩
  · rintro ⟨a,rfl⟩
    simp [tyCode,tree_roundtrip]

def plugTask (a b : Ty) (n : Nat) : Nat :=
  pack [1,tyCode a,n,tyCode b,0,0,0,0]

theorem plugTaskPrim : Primrec (fun p : Ty×Ty×Nat=>plugTask p.1 p.2.1 p.2.2) := by
  have ha : Primrec (fun p : Ty×Ty×Nat=>tyCode p.1) := Primrec.encode.comp Primrec.fst
  have hb : Primrec (fun p : Ty×Ty×Nat=>tyCode p.2.1) := Primrec.encode.comp (Primrec.fst.comp Primrec.snd)
  exact packPrim.comp (Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_cons.comp ha (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp hb (Primrec.const [0,0,0,0])))))

def plugCheck (a : Ty×Ty) (j : Nat) : Bool :=
  tyFlag (decode j).1 && taskAccept (decode j).2 (plugTask a.1 a.2 (decode j).1)

attribute [local irreducible] tyFlag plugTask
theorem plugCheckPrim : Primrec₂ plugCheck := by
  apply Primrec₂.mk
  change Primrec (fun p : (Ty×Ty)×Nat=>tyFlag (decode p.2).1 && taskAccept (decode p.2).2 (plugTask p.1.1 p.1.2 (decode p.2).1))
  have ha : Primrec (fun p : (Ty×Ty)×Nat=>p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : (Ty×Ty)×Nat=>p.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun p : (Ty×Ty)×Nat=>(decode p.2).1) := firstPrim.comp Primrec.snd
  exact Primrec.and.comp (tyFlagPrim.comp hc)
    (taskAcceptPR.comp (secondPrim.comp Primrec.snd)
      (plugTaskPrim.comp (ha.pair (hb.pair hc))))

theorem plugTaskExact (a b c : Ty) :
    plugTask a b (tyCode c)=relTaskCode (.tySub b a c 0) := by unfold plugTask; rfl

theorem plugCheckSound (a : Ty×Ty) (j : Nat) (h : plugCheck a j=true) :
    (decode j).1=tyCode (a.1.plug a.2) := by
  obtain ⟨hv,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u,hu⟩ := (tyFlagExact _).mp hv
  rw [←hu,plugTaskExact] at ha
  have e := taskAcceptSound _ _ ha
  change checkTySub a.2 0 a.1 u=true at e
  have eq := (checkTySub_exact _ _ _ _).mp e
  rw [←hu,←eq,tyCutEnv_zero]
  rfl

theorem plugCheckComplete (a : Ty×Ty) : ∃ j, plugCheck a j=true := by
  let u := a.1.plug a.2
  have e : (RelTask.tySub a.2 a.1 u 0).eval=true :=
    (checkTySub_exact _ _ _ _).mpr (by rw [tyCutEnv_zero];rfl)
  obtain ⟨fuel,hf⟩ := taskAcceptComplete _ e
  refine ⟨encode (tyCode u) fuel,?_⟩
  simp only [plugCheck,decoded,plugTaskExact]
  simp [(tyFlagExact _).mpr ⟨u,rfl⟩,hf]

def plugNumber (a : Ty×Ty) : Nat := tyCode (a.1.plug a.2)

theorem plugNumberComputable : Computable plugNumber := by
  apply (searchMapPartrec _ plugCheckPrim).of_eq_tot
  intro a
  obtain ⟨j,hj⟩ := plugCheckComplete a
  have hex : ∃ l, l ∈ Nat.rfind (fun j=>Part.some (plugCheck a j)) := by
    apply Part.dom_iff_mem.mp
    apply Nat.rfind_dom.mpr
    exact ⟨j,by simpa using hj,fun {_} _=>trivial⟩
  obtain ⟨l,hl⟩ := hex
  have e := Nat.mem_rfind.mp hl
  have hs := plugCheckSound a l (by simpa using e.1)
  rw [plugNumber,←hs]
  exact Part.mem_map _ hl

theorem plugComputable : Computable₂ Ty.plug := by
  apply Computable₂.mk
  exact Computable.encode_iff.mp plugNumberComputable

#print axioms plugComputable
#print axioms plugCheckSound
#print axioms plugCheckComplete
end NativeQuery.NativeRawTypePlugComputable
