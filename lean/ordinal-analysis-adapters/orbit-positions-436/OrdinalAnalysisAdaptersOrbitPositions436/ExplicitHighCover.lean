import OrdinalAnalysisAdaptersOrbitPositions436.IterativeNumericCover
import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code code_arg_lt code_tail_lt)

theorem generatorCodeLt {I : Index} (u : Nat) (d : RawTerm) {x : RawTerm}
    (hx : x∈generators I u d) : code x < code d := by
  induction d with
  | zero=>simp [generators] at hx
  | cons i a t ihA ihT=>
    rw [generators] at hx
    rcases List.mem_append.mp hx with h|h
    · by_cases e : I.before i u=true
      · simp [e] at h
      · simp only [e,Bool.false_eq_true,ite_false] at h
        rcases List.mem_cons.mp h with rfl|h
        · exact code_arg_lt _ _ _
        · exact Nat.lt_trans (ihA h) (code_arg_lt _ _ _)
    · exact Nat.lt_trans (ihT h) (code_tail_lt _ _ _)

/-- Explicit bound for the high-argument cover: no search through the
diagonal is needed. Every relevant generator of the threshold witness
is a proper generator subterm of the target or zero; its finite raw
code therefore bounds the earlier induction witness. -/
theorem highArgumentCodeBound {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLabels I a)(hd:domain C a=.high μ)
    (hmi:I.before μ i=false)(d:RawTerm)(hdL:rawLegal I d=true)
    (hda:rawBefore I d a=true)(hG:∀ y∈generators I i d,rawBefore I y a=true):
    rawBefore I d (highChild C a μ (code d+1))=true:=by
  have hm:=highTagValid C a ha hd
  have him:TagLe I i μ:=by
    rcases tagTri e hi hm with h|h|h
    · exact .inr h
    · exact .inl h
    · rw [hmi] at h;cases h
  induction d using (measure (fun t:RawTerm=>code t)).wf.induction with
  | h d ih=>
    obtain ⟨z,hz,hzb,hzlt,hzG⟩:=highThreshold C e S a ha hd d hdL hda
    have hzL:=rawLegalLabels _ hz
    have hn : ∀ y∈generators I i z, rawBefore I y (highChild C a μ (code d))=true := by
      intro y hy
      rcases hzG i hi him y hy with hyd|hyz
      · have ltCode := generatorCodeLt i d hyd
        have hh := ih y ltCode (generatorLegal i d hdL hyd) (hG y hyd)
          (fun x hx=>hG x (generatorNested i d hyd hx))
        have yle : code y+1≤code d := ltCode
        exact rawLtLe e (generatorLabels i z hzL hy) (highChildLabels C a ha hd _)
          (highChildLabels C a ha hd _) hh (highChildLe C e a ha hd yle)
      · subst y
        exact zeroLt I (highNonzero C a hd (highSequenceNonzero C a μ (code d)))
    have hzx:rawBefore I z (highSequence C a μ (code d+1))=true:=by
      change rawBefore I z (principal μ (highChild C a μ (code d)))=true
      cases z with
      | zero=>simp [principal,rawBefore]
      | cons j x t=>
        rcases hzb.1 with rfl|h
        · have hx:x∈generators I i (.cons j x t):=by
            simp [generators,hmi]
          simp [principal,rawBefore,hn x hx]
        · simp [principal,rawBefore,h]
    have hzAd:BranchAdmits I (domain C a) (.high z):=by
      rw [hd];exact ⟨hzL,hzb⟩
    exact rawTrans e (rawLegalLabels _ hdL) (branchLabels C a ha _ hzAd)
      (highChildLabels C a ha hd _) hzlt (highMonotone C a hd hzx)

/-- The exact countable collapsed-high cover has a transparent numerical
selector. In the nontrivial equal-leading-tag case the argument code
plus one is sufficient. -/
theorem collapsedHighCodeBound {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLabels I a)(hd:domain C a=.high μ)
    (hmi:I.before μ i=false)(d:RawTerm)(hdL:rawLegal I d=true)
    (hlt:rawBefore I d (principal i a)=true):
    rawBefore I d (branch C (principal i a) (.num
      (match d with | .zero=>0 | .cons k b _=>if k=i then code b+1 else 0)))=true:=by
  have han:a≠.zero:=by intro h;subst a;cases hd
  cases d with
  | zero=>rw [highIterative C han hd hmi];simp [principal,rawBefore]
  | cons j b t=>
    rcases belowPrincipalParts e hi ha hlt with h|⟨rfl,hba⟩
    · have hj := (legalParts hdL).1
      have neq : j≠i := by intro q;subst j;exact tagIrrefl e hi h
      change rawBefore I (.cons j b t) (branch C (principal i a) (.num (if j=i then code b+1 else 0)))=true
      rw [ite_eq_right neq,highIterative C han hd hmi]
      simp [principal,rawBefore,h]
    · obtain ⟨hi,hb,ht,hG,hh⟩:=legalParts hdL
      have hbL:=rawLegalLabels _ hb
      obtain hn:=highArgumentCodeBound C e S hi ha hd hmi b hb hba
        (fun y hy=>rawTrans e (generatorLabels j b hbL hy) hbL ha (hG y hy) hba)
      change rawBefore I (.cons j b t) (branch C (principal j a) (.num (if j=j then code b+1 else 0)))=true
      rw [ite_eq_left rfl,highIterative C han hd hmi]
      change rawBefore I (.cons j b t) (principal j (highChild C a μ (code b+1)))=true
      simp [principal,rawBefore,hn]

#print axioms generatorCodeLt
#print axioms highArgumentCodeBound
#print axioms collapsedHighCodeBound
end NativeLongAsk.OrderSemantic.OrbitPosition
