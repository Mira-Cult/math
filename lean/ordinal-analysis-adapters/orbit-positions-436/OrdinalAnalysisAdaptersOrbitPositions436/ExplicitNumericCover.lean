import OrdinalAnalysisAdaptersOrbitPositions436.ExplicitRepeatCover
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code)

def HasTagCover {I:Index}(C:CoherentTags I)(q:Nat→Nat→Nat) : Prop :=
  ∀ i f,I.valid i=true→C.kind i=.limit f→∀ j,I.valid j=true→I.before j i=true→I.before j (f (q i j))=true

/-- Explicit cover computed by structural recursion on the source raw
term. The high case uses the concrete generator-code bound. The only
external numerical operation is the strict cover of the input J tag. -/
def numericCoverBound {I:Index}(C:CoherentTags I)(q:Nat→Nat→Nat) : RawTerm→RawTerm→Nat
  | .zero,_ => 0
  | .cons i a (.cons j b t),d =>
    match d with
    | .zero=>0
    | .cons k x s=>if k=i ∧ x=a then numericCoverBound C q (.cons j b t) s else 0
  | .cons i .zero .zero,d=>
    match d with | .zero=>0 | .cons k _ _=>q i k
  | .cons i (.cons j b t) .zero,d=>
    match d with
    | .zero=>0
    | .cons k x s=>
      if k=i then
        match domain C (.cons j b t) with
        | .empty=>0
        | .successor=>code (.cons k x s)
        | .numeric=>numericCoverBound C q (.cons j b t) x
        | .high _=>code x+1
      else 0
termination_by t _=>sizeOf t
decreasing_by
  all_goals simp
  omega

theorem numericCoverBoundExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (q:Nat→Nat→Nat)(hq:HasTagCover C q)
    (a:RawTerm)(ha:rawLabels I a)(hd:domain C a=.numeric)
    (d:RawTerm)(hdL:rawLegal I d=true)(hlt:rawBefore I d a=true):
    rawBefore I d (branch C a (.num (numericCoverBound C q a d)))=true:=by
  induction a generalizing d with
  | zero=>cases hd
  | cons i b t ib it=>
    cases t with
    | cons j a t=>
      cases d with
      | zero=>simp [numericCoverBound,branch,rawBefore]
      | cons k x s=>
        rcases rawConsLeParts (.inr hlt) with h|⟨he,v⟩
        · have neq:k≠i:=by intro he;subst k;exact tagIrrefl e ha.1 h
          simp [numericCoverBound,neq,branch,rawBefore,h]
        · subst k
          rcases v with v|⟨he,hs⟩
          · have neq:x≠b:=by intro he;subst x;exact rawIrrefl e ha.2.1 v
            simp [numericCoverBound,neq,branch,rawBefore,v]
          · subst x
            have hs':rawBefore I s (.cons j a t)=true:=by
              rcases hs with he|hs
              · subst s;exact False.elim (rawIrrefl e ha hlt)
              · exact hs
            have hsL:rawLegal I s=true:=(legalParts hdL).2.2.1
            have hn:=it ha.2.2 hd s hsL hs'
            simp only [numericCoverBound,true_and,branch]
            exact rawPrefix I i b hn
    | zero=>
      cases b with
      | zero=>
        rw [domain] at hd
        cases h:C.kind i with
        | zero=>simp [h] at hd
        | succ μ=>simp [h] at hd
        | limit f=>
          cases d with
          | zero=>simp [numericCoverBound,branch,h,principal,rawBefore]
          | cons j b t=>
            have hj:I.valid j=true:=(legalParts hdL).1
            have hjlt:=belowZeroPrincipal e ha.1 hlt
            have hn:=hq i f ha.1 h j hj hjlt
            simp [numericCoverBound,branch,h,principal,rawBefore,BranchInput.numValue,hn]
      | cons j b t=>
        rw [domain] at hd
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse] at hd
        | successor=>
          have h0:BranchAdmits I (domain C (.cons j b t)) (.num 0):=by rw [h];rfl
          have hpredL:=branchLabels C _ ha.2.1 _ h0
          cases d with
          | zero=>simp [numericCoverBound,branch,h,repeatRaw,BranchInput.numValue,rawBefore]
          | cons k x s=>
            rcases belowPrincipalParts e ha.1 ha.2.1 hlt with htag|⟨rfl,harg⟩
            · have neq:k≠i:=by intro he;subst k;exact tagIrrefl e ha.1 htag
              simp [numericCoverBound,neq,branch,h,repeatRaw,BranchInput.numValue,rawBefore,htag]
            · have hxL:=rawLegalLabels _ (legalParts hdL).2.1
              have hxp:=successorPredCover C e _ ha.2.1 h x hxL harg
              have hhead:=headOfLeArg e (i:=k) (t:=s) hpredL hxL hxp
              have hn:=repeatCoverAt e ha.1 hpredL _ hdL hhead _ (Nat.le_refl _)
              simpa [numericCoverBound,branch,h,BranchInput.numValue] using hn
        | numeric=>
          cases d with
          | zero=>simp [numericCoverBound,branch,h,principal,rawBefore]
          | cons k x s=>
            rcases belowPrincipalParts e ha.1 ha.2.1 hlt with htag|⟨rfl,harg⟩
            · have neq:k≠i:=by intro he;subst k;exact tagIrrefl e ha.1 htag
              simp [numericCoverBound,neq,branch,h,principal,rawBefore,htag]
            · have hn:=ib ha.2.1 h x (legalParts hdL).2.1 harg
              simp [numericCoverBound,branch,h,principal,rawBefore,hn]
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp [h,Domain.collapse,hb] at hd
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hb
            have hn:=collapsedHighCodeBound C e S ha.1 ha.2.1 h hf d hdL hlt
            cases d with
            | zero=>simpa [numericCoverBound,principal] using hn
            | cons k x s=>simpa [numericCoverBound,h,principal] using hn

#print axioms numericCoverBoundExact
end NativeLongAsk.OrderSemantic.OrbitPosition
