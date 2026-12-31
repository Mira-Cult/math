import OrdinalAnalysisAdaptersOrbitPositions436.ExplicitHighCover
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code code_tail_lt)
/-- The raw code of a legal target bounds its list length; a repetition
of that many plus one copies is a strict cover whenever its head is
bounded by the selected principal. -/
theorem repeatCoverAt {I:Index}(e:Encoding I){i:Nat}{a:RawTerm}(hi:I.valid i=true)
    (ha:rawLabels I a)(d:RawTerm)(hd:rawLegal I d=true)(hh:headOK I i a d=true)
    (n : Nat)(dn : code d≤n) :
    rawBefore I d (repeatRaw i a (n+1))=true:=by
  induction d generalizing n with
  | zero=>simp [repeatRaw,rawBefore]
  | cons j b t ib it=>
    obtain ⟨hj,hb,ht,hg,hhead⟩:=legalParts hd
    simp only [headOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    rcases hh with h|⟨rfl,h⟩
    · simp [repeatRaw,rawBefore,h]
    · have hbL:=rawLegalLabels _ hb
      have hn:rawBefore I a b≠true:=by intro q;simp [q] at h
      rcases rawNotLt e ha hbL hn with he|hlt
      · subst b
        have hcode := code_tail_lt j a t
        cases n with
        | zero=>omega
        | succ n=>
          have dn' : code t≤n := by omega
          exact rawPrefix I j a (it ht hhead n dn')
      · simp [repeatRaw,rawBefore,hlt]

/-- Explicit size bound for the largest-tag tower, following the head
argument only. No raw-order search is used. -/
theorem towerCoverAt {I:Index}(G:GreatestTag I)(t:RawTerm)(ht:rawLabels I t)
    (n : Nat)(hn : code t<n): rawBefore I t (tower I n)=true:=by
  induction t generalizing n with
  | zero=>
    cases n with
    | zero=>simp [ParameterFreeReaders.Buchholz.code] at hn
    | succ n=>simp [tower,principal,rawBefore]
  | cons j a t ia it=>
    have harg := ParameterFreeReaders.Buchholz.code_arg_lt j a t
    cases n with
    | zero=>omega
    | succ n=>
      have hna : code a<n := by omega
      rcases G.max j ht.1 with rfl|h
      · simp [tower,principal,rawBefore,ia ht.2.1 n hna]
      · simp [tower,principal,rawBefore,h]

theorem topSequenceCodeCover {I:Index}(G:GreatestTag I)(b:Nat)
    (hb:(collapseIndex I).valid b=true)(hn:b≠0):
    (collapseIndex I).before b (topSequence I b)=true:=by
  cases b with
  | zero=>contradiction
  | succ b=>
    simp [collapseIndex] at hb
    have h := ParameterFreeReaders.Buchholz.code_uncode b
    cases e : ParameterFreeReaders.Buchholz.uncode b with
    | zero=>
      simp [collapseIndex,topSequence,ParameterFreeReaders.Buchholz.uncode_code,e,topChild,principal,rawBefore]
    | cons i a t=>
      have hcount:i=I.bottom:=by simpa [e,countable] using hb.2
      have ha : rawLabels I a := by
        have hv:=rawLegalLabels _ hb.1
        rw [e] at hv
        exact hv.2.1
      have harg:=ParameterFreeReaders.Buchholz.code_arg_lt i a t
      rw [e] at h
      have hlt: code a < b+1 := by omega
      have hdom := towerCoverAt G a ha _ hlt
      simp [collapseIndex,topSequence,ParameterFreeReaders.Buchholz.uncode_code,e,hcount,topChild,principal,rawBefore,hdom]

#print axioms repeatCoverAt
#print axioms towerCoverAt
#print axioms topSequenceCodeCover
end NativeLongAsk.OrderSemantic.OrbitPosition
