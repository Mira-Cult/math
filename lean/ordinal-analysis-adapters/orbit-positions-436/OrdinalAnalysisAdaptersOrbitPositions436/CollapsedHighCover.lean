import OrdinalAnalysisAdaptersOrbitPositions436.HighThreshold
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

theorem generatorLegal {I:Index}(u:Nat)(a:RawTerm)(ha:rawLegal I a=true)
    {x:RawTerm}(hx:x∈generators I u a):rawLegal I x=true:=by
  induction a with
  | zero=>simp [generators] at hx
  | cons j b t ib it=>
    obtain ⟨hj,hb,ht,hg,hh⟩:=legalParts ha
    rw [generators] at hx
    rcases List.mem_append.mp hx with hx|hx
    · by_cases h:I.before j u=true
      · simp [h] at hx
      · simp only [h,Bool.false_eq_true,ite_false] at hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hb
        · exact ib hb hx
    · exact it ht hx

theorem highFiniteCover {I:Index}(C:CoherentTags I)(e:Encoding I)
    (a:RawTerm)(ha:rawLabels I a){μ:Nat}(hd:domain C a=.high μ)
    (xs:List RawTerm)(hL:∀ x∈xs,rawLabels I x)
    (h:∀ x∈xs,∃ n,rawBefore I x (highChild C a μ n)=true):
    ∃ n,∀ x∈xs,rawBefore I x (highChild C a μ n)=true:=by
  induction xs with
  | nil=>exact ⟨0,by intro x hx;cases hx⟩
  | cons x xs ih=>
    obtain ⟨n,hn⟩:=h x List.mem_cons_self
    obtain ⟨m,hm⟩:=ih (fun y hy=>hL y (List.mem_cons_of_mem _ hy))
      (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    refine ⟨max n m,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact rawLtLe e (hL y List.mem_cons_self) (highChildLabels C a ha hd n)
        (highChildLabels C a ha hd _) hn (highChildLe C e a ha hd (Nat.le_max_left _ _))
    · exact rawLtLe e (hL y (List.mem_cons_of_mem _ hy)) (highChildLabels C a ha hd m)
        (highChildLabels C a ha hd _) (hm y hy) (highChildLe C e a ha hd (Nat.le_max_right _ _))

/-- The recursive auxiliary claim in the collapsed-high cofinality proof.
The induction is genuinely on the syntax size of the legal target, not
on an assumed well-order of raw ordinal terms. -/
theorem highArgumentCover {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLabels I a)(hd:domain C a=.high μ)
    (hmi:I.before μ i=false)(d:RawTerm)(hdL:rawLegal I d=true)
    (hda:rawBefore I d a=true)(hG:∀ y∈generators I i d,rawBefore I y a=true):
    ∃ n,rawBefore I d (highChild C a μ n)=true:=by
  have hm:=highTagValid C a ha hd
  have him:TagLe I i μ:=by
    rcases tagTri e hi hm with h|h|h
    · exact .inr h
    · exact .inl h
    · rw [hmi] at h;cases h
  induction d using (measure (fun t:RawTerm=>sizeOf t)).wf.induction with
  | h d ih=>
    obtain ⟨z,hz,hzb,hzlt,hzG⟩:=highThreshold C e S a ha hd d hdL hda
    have hzL:=rawLegalLabels _ hz
    have hfinite : ∀ y∈generators I i z,∃ n,rawBefore I y (highChild C a μ n)=true:=by
      intro y hy
      rcases hzG i hi him y hy with hyd|hyz
      · exact ih y (generatorSize i d hyd) (generatorLegal i d hdL hyd) (hG y hyd)
          (fun x hx=>hG x (generatorNested i d hyd hx))
      · subst y
        exact ⟨0,zeroLt I (highNonzero C a hd (highSequenceNonzero C a μ 0))⟩
    obtain ⟨n,hn⟩:=highFiniteCover C e a ha hd _ (fun x hx=>generatorLabels i z hzL hx) hfinite
    have hzx:rawBefore I z (highSequence C a μ (n+1))=true:=by
      change rawBefore I z (principal μ (highChild C a μ n))=true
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
    exact ⟨n+1, rawTrans e (rawLegalLabels _ hdL) (branchLabels C a ha _ hzAd)
      (highChildLabels C a ha hd _) hzlt (highMonotone C a hd hzx)⟩

/-- Strict cofinal cover for the new iterative collapsed-high rule itself.
A finite structural computation produces a successful numerical child
for every legal predecessor; no raw-WF premise is used. -/
theorem collapsedHighCover {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLabels I a)(hd:domain C a=.high μ)
    (hmi:I.before μ i=false)(d:RawTerm)(hdL:rawLegal I d=true)
    (hlt:rawBefore I d (principal i a)=true):
    ∃ n,rawBefore I d (branch C (principal i a) (.num n))=true:=by
  have han:a≠.zero:=by intro h;subst a;cases hd
  cases d with
  | zero=>
    exact ⟨0,by rw [highIterative C han hd hmi];simp [principal,rawBefore]⟩
  | cons j b t=>
    rcases belowPrincipalParts e hi ha hlt with h|⟨rfl,hba⟩
    · exact ⟨0,by rw [highIterative C han hd hmi];simp [principal,rawBefore,h]⟩
    · obtain ⟨hi,hb,ht,hG,hh⟩:=legalParts hdL
      have hbL:=rawLegalLabels _ hb
      obtain ⟨n,hn⟩:=highArgumentCover C e S hi ha hd hmi b hb hba
        (fun y hy=>rawTrans e (generatorLabels j b hbL hy) hbL ha (hG y hy) hba)
      refine ⟨n,?_⟩
      rw [highIterative C han hd hmi]
      change rawBefore I (.cons j b t) (principal j (highChild C a μ n))=true
      simp [principal,rawBefore,hn]

#print axioms highArgumentCover
#print axioms collapsedHighCover
end NativeLongAsk.OrderSemantic.OrbitPosition
