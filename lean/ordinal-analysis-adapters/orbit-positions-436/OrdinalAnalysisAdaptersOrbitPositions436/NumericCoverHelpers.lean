import OrdinalAnalysisAdaptersOrbitPositions436.CollapsedHighCover
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

theorem rawPrefixLe (I:Index)(i:Nat)(a:RawTerm){s t:RawTerm}(h:RawLe I s t):
    RawLe I (.cons i a s) (.cons i a t):=by
  rcases h with rfl|h
  · exact .inl rfl
  · exact .inr (rawPrefix I i a h)

/-- The unique successor branch is an immediate predecessor in the raw
lexicographic order. A legal target assumption is not needed here. -/
theorem successorPredCover {I:Index}(C:CoherentTags I)(e:Encoding I)
    (t:RawTerm)(ht:rawLabels I t)(hd:domain C t=.successor)
    (d:RawTerm)(hdL:rawLabels I d)(h:rawBefore I d t=true):
    RawLe I d (branch C t (.num 0)):=by
  induction t generalizing d with
  | zero=>cases hd
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [branch]
      cases d with
      | zero=>exact .inr (by simp [rawBefore])
      | cons k x s=>
        rcases rawConsLeParts (.inr h) with h'|⟨he,q⟩
        · exact .inr (by simp [rawBefore,h'])
        · subst k
          rcases q with q|⟨he,hs⟩
          · exact .inr (by simp [rawBefore,q])
          · subst x
            have hs':rawBefore I s (.cons j b t)=true:=by
              rcases hs with he|hs
              · subst s;exact False.elim (rawIrrefl e ht h)
              · exact hs
            exact rawPrefixLe I i a (it ht.2.2 hd s hdL.2.2 hs')
    | zero=>
      cases a with
      | zero=>
        rw [domain] at hd
        rw [branch]
        cases he:C.kind i with
        | succ j=>simp [he] at hd
        | limit f=>simp [he] at hd
        | zero=>
          have hi:=C.zeroExact i ht.1 he
          subst i
          cases d with
          | zero=>exact .inl rfl
          | cons j b s=>
            have hlt:=belowZeroPrincipal e C.bottomValid h
            rcases C.min j hdL.1 with he|he
            · subst j;exact False.elim (tagIrrefl e C.bottomValid hlt)
            · exact False.elim (tagAsymm e C.bottomValid hdL.1 he hlt)
      | cons j b t=>
        rw [domain] at hd
        cases he:domain C (.cons j b t) <;>simp [he,Domain.collapse] at hd
        split at hd <;>simp_all

/-- A sufficiently long repetition of a principal dominates every
legal finite list whose leading principal is at most that principal. -/
theorem repeatCover {I:Index}(e:Encoding I){i:Nat}{a:RawTerm}(hi:I.valid i=true)
    (ha:rawLabels I a)(d:RawTerm)(hd:rawLegal I d=true)(hh:headOK I i a d=true):
    ∃ n,rawBefore I d (repeatRaw i a (n+1))=true:=by
  induction d with
  | zero=>exact ⟨0,by simp [repeatRaw,rawBefore]⟩
  | cons j b t ib it=>
    obtain ⟨hj,hb,ht,hg,hhead⟩:=legalParts hd
    simp only [headOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    rcases hh with h|⟨rfl,h⟩
    · exact ⟨0,by simp [repeatRaw,rawBefore,h]⟩
    · have hbL:=rawLegalLabels _ hb
      have hn:rawBefore I a b≠true:=by intro q;simp [q] at h
      rcases rawNotLt e ha hbL hn with he|hlt
      · subst b
        obtain ⟨n,hn⟩:=it ht hhead
        exact ⟨n+1,rawPrefix I j a hn⟩
      · exact ⟨0,by simp [repeatRaw,rawBefore,hlt]⟩

theorem headOfLeArg {I:Index}(e:Encoding I){i:Nat}{a b t:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(h:RawLe I b a):
    headOK I i a (.cons i b t)=true:=by
  rcases h with rfl|h
  · have q:rawBefore I b b=false:=Bool.eq_false_iff.mpr (rawIrrefl e hb)
    simp [headOK,q]
  · have q:rawBefore I a b=false:=Bool.eq_false_iff.mpr (rawAsymm e hb ha h)
    simp [headOK,q]

#print axioms successorPredCover
#print axioms repeatCover
end NativeLongAsk.OrderSemantic.OrbitPosition
