import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherentHelpers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

noncomputable def properKind {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true):TagCase:=
  match h:domain C a with
  | .empty=>.zero
  | .successor=>.succ (code (branch C a (.num 0))+1)
  | .numeric=>.limit (fun n=>code (normalizedBranch C e S a ha h n)+1)
  | .high _=>.zero

noncomputable def collapseKind {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (n:Nat):TagCase:=
  if n=0 then .limit (topSequence I) else
    let a:=uncode (n-1)
    if h:rawLegal I a=true then properKind C e S a h else .zero

theorem collapseKindTop {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C):
    collapseKind C e S 0=.limit (topSequence I):=by simp [collapseKind]
theorem collapseKindProper {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true):
    collapseKind C e S (code a+1)=properKind C e S a ha:=by
  simp [collapseKind,uncode_code,ha]
theorem collapseKindZero {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C):
    collapseKind C e S (code .zero+1)=.zero:=by
  rw [collapseKindProper C e S _ rfl]
  rfl
theorem collapseKindSucc {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.successor):
    collapseKind C e S (code a+1)=.succ (code (branch C a (.num 0))+1):=by
  rw [collapseKindProper C e S a ha]
  unfold properKind
  split <;>simp_all
theorem collapseKindNumeric {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.numeric):
    collapseKind C e S (code a+1)=.limit (fun n=>code (normalizedBranch C e S a ha h n)+1):=by
  rw [collapseKindProper C e S a ha]
  unfold properKind
  split <;>simp_all

theorem collapseKindEmpty {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.empty):
    collapseKind C e S (code a+1)=.zero:=by
  rw [collapseKindProper C e S a ha]
  unfold properKind
  split <;>simp_all
theorem collapseKindHigh {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true){μ:Nat}(h:domain C a=.high μ):
    collapseKind C e S (code a+1)=.zero:=by
  rw [collapseKindProper C e S a ha]
  unfold properKind
  split <;>simp_all

theorem collapseValidCases {I:Index}(n:Nat)(h:(collapseIndex I).valid n=true):
    n=0∨∃ a,rawLegal I a=true∧countable I a=true∧n=code a+1:=by
  cases n with
  | zero=>exact .inl rfl
  | succ n=>
    have h':rawLegal I (uncode n)=true∧countable I (uncode n)=true:=by
      simpa [collapseIndex] using h
    exact .inr ⟨uncode n,h'.1,h'.2,(collapseUncodeCode n).symm⟩

theorem normalizedCollapseValid {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hc:countable I a=true)(h:domain C a=.numeric)(n:Nat):
    (collapseIndex I).valid (code (normalizedBranch C e S a ha h n)+1)=true:=
  collapseCodeValid _ (normalizedLegal C e S a ha h n)
    (countableNumericalBranch C a hc _)

theorem normalizedCollapseBefore {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.numeric)(n:Nat):
    (collapseIndex I).before (code (normalizedBranch C e S a ha h n)+1) (code a+1)=true:=by
  rw [collapseCodeBefore]
  exact normalizedBelow C e S a ha h n

/-- Actual coherent successor and limit structure on the complete
countable raw collapse index. Every proper limit uses the recursive
normalization; the greatest position uses the canonical tower. -/
noncomputable def collapseCoherent {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I):CoherentTags (collapseIndex I) where
  kind:=collapseKind C e S
  bottomValid:=collapseCodeValid .zero rfl rfl
  bottomZero:=collapseKindZero C e S
  zeroExact:=by
    intro n hn h
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · rw [collapseKindTop] at h;cases h
    · by_cases hz:a=.zero
      · subst a;rfl
      · rcases properCountableDomain C e a ha hc hz with hd|hd
        · rw [collapseKindSucc C e S a ha hd] at h;cases h
        · rw [collapseKindNumeric C e S a ha hd] at h;cases h
  min:=by
    intro n hn
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · exact .inr (by simp [collapseIndex,ParameterFreeReaders.Buchholz.code])
    · by_cases hz:a=.zero
      · subst a;exact .inl rfl
      · exact .inr (by change (collapseIndex I).before (code .zero+1) (code a+1)=true
                       rw [collapseCodeBefore];exact zeroLt I hz)
  succValid:=by
    intro n j hn h
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · rw [collapseKindTop] at h;cases h
    · by_cases hz:a=.zero
      · subst a;rw [collapseKindZero] at h;cases h
      · rcases properCountableDomain C e a ha hc hz with hd|hd
        · rw [collapseKindSucc C e S a ha hd] at h
          cases h
          have h0:BranchAdmits I (domain C a) (.num 0):=by rw [hd];rfl
          refine ⟨collapseBranchValid C e a ha hc h0,?_⟩
          rw [collapseCodeBefore]
          exact branchStrict C e a (rawLegalLabels _ ha) _ h0
        · rw [collapseKindNumeric C e S a ha hd] at h;cases h
  limitValid:=by
    intro n f hn h k
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · rw [collapseKindTop] at h
      cases h
      exact ⟨topSequenceValid C e G k,by simp [collapseIndex,topSequence]⟩
    · by_cases hz:a=.zero
      · subst a;rw [collapseKindZero] at h;cases h
      · rcases properCountableDomain C e a ha hc hz with hd|hd
        · rw [collapseKindSucc C e S a ha hd] at h;cases h
        · rw [collapseKindNumeric C e S a ha hd] at h
          cases h
          exact ⟨normalizedCollapseValid C e S a ha hc hd k,
            normalizedCollapseBefore C e S a ha hd k⟩
  limitCover:=by
    intro n f hn h j hj hjlt
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · rw [collapseKindTop] at h
      cases h
      have hjnz:j≠0:=by intro q;subst j;simp [collapseIndex] at hjlt
      exact topSequenceCover G j hj hjnz
    · by_cases hz:a=.zero
      · subst a;rw [collapseKindZero] at h;cases h
      · rcases properCountableDomain C e a ha hc hz with hd|hd
        · rw [collapseKindSucc C e S a ha hd] at h;cases h
        · rw [collapseKindNumeric C e S a ha hd] at h
          cases h
          rcases collapseValidCases j hj with rfl|⟨d,hdL,hdc,rfl⟩
          · simp [collapseIndex] at hjlt
          · rw [collapseCodeBefore] at hjlt
            obtain ⟨n,hn⟩:=normalizedCover C e S a ha hd d hdL hjlt
            exact ⟨n,by rw [collapseCodeBefore];exact hn⟩

theorem collapseImmediate {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (G:GreatestTag I):ImmediateSuccessors (collapseCoherent C e S G) where
  cover:=by
    intro n μ hn h j hj hjlt
    change collapseKind C e S n=.succ μ at h
    rcases collapseValidCases n hn with rfl|⟨a,ha,hc,rfl⟩
    · rw [collapseKindTop] at h;cases h
    · by_cases hz:a=.zero
      · subst a;rw [collapseKindZero] at h;cases h
      · rcases properCountableDomain C e a ha hc hz with hd|hd
        · rw [collapseKindSucc C e S a ha hd] at h
          cases h
          rcases collapseValidCases j hj with rfl|⟨d,hdL,hdc,rfl⟩
          · simp [collapseIndex] at hjlt
          · rw [collapseCodeBefore] at hjlt
            rcases successorPredCover C e a (rawLegalLabels _ ha) hd d (rawLegalLabels _ hdL) hjlt with q|q
            · exact .inl (congrArg (fun t=>ParameterFreeReaders.Buchholz.code t+1) q)
            · exact .inr (by rw [collapseCodeBefore];exact q)
        · rw [collapseKindNumeric C e S a ha hd] at h;cases h

theorem collapseGreatest (I:Index):GreatestTag (collapseIndex I) where
  valid:=rfl
  max:=by intro n hn;by_cases h:n=0
          · exact .inl h
          · exact .inr (by simp [collapseIndex,h])

#print axioms collapseCoherent
#print axioms collapseImmediate
end NativeLongAsk.OrderSemantic.OrbitPosition
