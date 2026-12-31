import ParameterFreeReadersCoding.BuchholzURawPRCheck

set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

/-- Canonical U_N code in the ordinary numerical comparator: its
index-zero principal encloses the complete generated argument. -/
def imagePR : PR 2 :=
  let N : PR 2 := .proj 0
  let t : PR 2 := .proj 1
  chooseZero t .zero
    (chooseZero (nodeIndex t)
      (chooseZero (nodeTail t) (two rawGeneratedPR N (nodeArg t)) .zero) .zero)

theorem imagePRExact (N t : Nat) :
    test imagePR N t=1 ↔ ∃ a,RawGenerated N a ∧ t=code (D 0 a) := by
  unfold test imagePR nodeIndex nodeTail nodeArg
  simp only [runChoose,runOne,runFirst,runSecond,runPred,runTwo]
  change (if t=0 then 0 else if (Aperture.Batch.decode (t-1)).1=0 then
    if (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).2=0 then
      test rawGeneratedPR N (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).1 else 0 else 0)=1 ↔ _
  cases t with
  | zero=>
    simp only [ite_true]
    constructor
    · intro h; omega
    · rintro ⟨a,_,h⟩
      simp [D,code] at h
  | succ t =>
    let p := Aperture.Batch.decode t
    let q := Aperture.Batch.decode p.2
    change (if p.1=0 then if q.2=0 then test rawGeneratedPR N q.1 else 0 else 0)=1 ↔ _
    constructor
    · intro h
      have hp:p.1=0:=by by_cases e:p.1=0; exact e; simp [e] at h
      have hq:q.2=0:=by by_cases e:q.2=0; exact e; simp [hp,e] at h
      refine ⟨uncode q.1, (rawGeneratedPRExact _ _).mp (by simpa [hp,hq] using h),?_⟩
      have e := encoded t
      have e' := encoded p.2
      change encode p.1 p.2=t at e
      change encode q.1 q.2=p.2 at e'
      rw [hp,←e',hq] at e
      simp [D,code,code_uncode,e]
    · rintro ⟨a,ha,e⟩
      have he:t=encode 0 (encode (code a) 0):=Nat.succ.inj e
      have ep:p=(0,encode (code a) 0):=by unfold p; rw [he,decoded]
      have eq:q=(code a,0):=by unfold q; rw [ep,decoded]
      rw [ep,eq]
      simp only [ite_true]
      exact (rawGeneratedPRExact N _).mpr (by simpa only [uncode_code] using ha)

#print axioms imagePRExact
end ParameterFreeReaders.Buchholz.Relative
