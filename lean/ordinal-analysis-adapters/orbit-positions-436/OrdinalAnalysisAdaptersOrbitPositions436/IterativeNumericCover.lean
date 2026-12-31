import OrdinalAnalysisAdaptersOrbitPositions436.NumericCoverHelpers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

/-- Strict cover for every legal predecessor of a numerical branch.
This is the complete finite-syntax theorem corresponding to the paper's
cofinality lemma, including the new nonconstant high iteration. -/
theorem numericalCover {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLabels I a)(hd:domain C a=.numeric)
    (d:RawTerm)(hdL:rawLegal I d=true)(hlt:rawBefore I d a=true):
    ∃ n,rawBefore I d (branch C a (.num n))=true:=by
  induction a generalizing d with
  | zero=>cases hd
  | cons i b t ib it=>
    cases t with
    | cons j a t=>
      cases d with
      | zero=>exact ⟨0,by rw [branch];simp [rawBefore]⟩
      | cons k x s=>
        rcases rawConsLeParts (.inr hlt) with h|⟨he,q⟩
        · exact ⟨0,by rw [branch];simp [rawBefore,h]⟩
        · subst k
          rcases q with q|⟨he,hs⟩
          · exact ⟨0,by rw [branch];simp [rawBefore,q]⟩
          · subst x
            have hs':rawBefore I s (.cons j a t)=true:=by
              rcases hs with he|hs
              · subst s;exact False.elim (rawIrrefl e ha hlt)
              · exact hs
            have hsL:rawLegal I s=true:=(legalParts hdL).2.2.1
            obtain ⟨n,hn⟩:=it ha.2.2 hd s hsL hs'
            exact ⟨n,by rw [branch];exact rawPrefix I i b hn⟩
    | zero=>
      cases b with
      | zero=>
        rw [domain] at hd
        cases h:C.kind i with
        | zero=>simp [h] at hd
        | succ μ=>simp [h] at hd
        | limit f=>
          cases d with
          | zero=>exact ⟨0,by rw [branch,h];simp [principal,rawBefore]⟩
          | cons j b t=>
            have hj: I.valid j=true:=(legalParts hdL).1
            have hjlt:=belowZeroPrincipal e ha.1 hlt
            obtain ⟨n,hn⟩:=C.limitCover i f ha.1 h j hj hjlt
            exact ⟨n,by rw [branch,h];simp [principal,rawBefore,BranchInput.numValue,hn]⟩
      | cons j b t=>
        rw [domain] at hd
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse] at hd
        | successor=>
          have h0:BranchAdmits I (domain C (.cons j b t)) (.num 0):=by rw [h];rfl
          have hpredL:=branchLabels C _ ha.2.1 _ h0
          cases d with
          | zero=>exact ⟨0,by rw [branch];simp [h,repeatRaw,BranchInput.numValue,rawBefore]⟩
          | cons k x s=>
            rcases belowPrincipalParts e ha.1 ha.2.1 hlt with htag|⟨rfl,harg⟩
            · exact ⟨0,by rw [branch];simp [h,repeatRaw,BranchInput.numValue,rawBefore,htag]⟩
            · have hxL:=rawLegalLabels _ (legalParts hdL).2.1
              have hxp:=successorPredCover C e _ ha.2.1 h x hxL harg
              have hhead:=headOfLeArg e (i:=k) (t:=s) hpredL hxL hxp
              obtain ⟨n,hn⟩:=repeatCover e ha.1 hpredL _ hdL hhead
              exact ⟨n,by rw [branch];simpa [h,BranchInput.numValue] using hn⟩
        | numeric=>
          cases d with
          | zero=>exact ⟨0,by rw [branch];simp [h,principal,rawBefore]⟩
          | cons k x s=>
            rcases belowPrincipalParts e ha.1 ha.2.1 hlt with htag|⟨rfl,harg⟩
            · exact ⟨0,by rw [branch];simp [h,principal,rawBefore,htag]⟩
            · obtain ⟨n,hn⟩:=ib ha.2.1 h x (legalParts hdL).2.1 harg
              exact ⟨n,by rw [branch];simp [h,principal,rawBefore,hn]⟩
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp [h,Domain.collapse,hb] at hd
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hb
            exact collapsedHighCover C e S ha.1 ha.2.1 h hf d hdL hlt

/-- A consecutive-increase-free strict cover can be normalized by
choosing at each stage a branch above both the preceding selected branch
and the next raw branch. This construction searches only the
independently computed, total raw branch comparison. -/
theorem numericSuccessorCover {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)
    (n m:Nat):
    ∃ k,rawBefore I (branch C a (.num n)) (branch C a (.num k))=true∧
      rawBefore I (branch C a (.num m)) (branch C a (.num k))=true:=by
  have hL:=rawLegalLabels _ ha
  have hn:BranchAdmits I (domain C a) (.num n):=by rw [hd];trivial
  have hm:BranchAdmits I (domain C a) (.num m):=by rw [hd];trivial
  have hnL:=legalBranch C e a ha _ hn trivial
  have hmL:=legalBranch C e a ha _ hm trivial
  have hnt:=branchStrict C e a hL _ hn
  have hmt:=branchStrict C e a hL _ hm
  rcases rawTri e (rawLegalLabels _ hnL) (rawLegalLabels _ hmL) with h|h|h
  · obtain ⟨k,hk⟩:=numericalCover C e S a hL hd _ hmL hmt
    exact ⟨k,rawTrans e (rawLegalLabels _ hnL) (rawLegalLabels _ hmL)
      (branchLabels C a hL (.num k) (by rw [hd];trivial)) h hk,hk⟩
  · obtain ⟨k,hk⟩:=numericalCover C e S a hL hd _ hmL hmt
    exact ⟨k,by rw [h];exact hk,hk⟩
  · obtain ⟨k,hk⟩:=numericalCover C e S a hL hd _ hnL hnt
    exact ⟨k,hk,rawTrans e (rawLegalLabels _ hmL) (rawLegalLabels _ hnL)
      (branchLabels C a hL (.num k) (by rw [hd];trivial)) h hk⟩

#print axioms numericalCover
#print axioms numericSuccessorCover
end NativeLongAsk.OrderSemantic.OrbitPosition
