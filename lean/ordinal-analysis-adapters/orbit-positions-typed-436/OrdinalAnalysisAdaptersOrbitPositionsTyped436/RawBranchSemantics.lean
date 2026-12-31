import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchNumeric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainTableSemantics
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode code_arg_lt code_tail_lt)
open Aperture.Bridge Aperture.Code

def DomainTableRep {I : Index} (C : CoherentTags I) (t : Term) : Prop :=
  ∀ a,rawLabels I a→∀ n,NumRep (code a) n→DomainRep (domain C a) (.app t n)

theorem branchInputNumRep (k v : Nat) (kt vt : Term) (hk : NumRep k kt) (hv : NumRep v vt) :
    NumRep (codedBranchInput k v).numValue (rawChooseLazy CN kt vt (NativeLongAsk.numeral 0)) := by
  by_cases e:k=0
  · subst k;exact chooseNumZero hk hv
  · have h:=chooseNumNonzero (z:=vt) hk e (canonicalNumRep 0)
    simpa [codedBranchInput,e,BranchInput.numValue] using h

theorem branchInputHighRep (k v : Nat) (kt vt : Term) (hk : NumRep k kt) (hv : NumRep v vt) :
    NumRep (code (codedBranchInput k v).highValue) (rawChooseLazy CN kt (NativeLongAsk.numeral 0) vt) := by
  by_cases e:k=0
  · subst k;exact chooseNumZero hk (canonicalNumRep 0)
  · have h:=chooseNumNonzero (z:=NativeLongAsk.numeral 0) hk e hv
    simpa [codedBranchInput,e,BranchInput.highValue,code_uncode] using h

theorem rawBranchBodyRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp bottom domains n tab kt vt : Term) (a : RawTerm) (k v : Nat)
    (ha : rawLabels I a) (hn : NumRep (code a) n) (hk : NumRep k kt) (hv : NumRep v vt)
    (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp) (hb : NumRep I.bottom bottom)
    (hdm : DomainTableRep C domains)
    (htab : PartialLookupRep (BranchValue C) (fun i=>rawLabels I (uncode i)) uncode (code a) tab) :
    NumRep (code (branch C a (codedBranchInput k v)))
      (rawBranchBody g idx cmp bottom domains n tab kt vt) := by
  cases a with
  | zero=>
    rw [branch]
    unfold rawBranchBody
    exact chooseNumZero hn (canonicalNumRep 0)
  | cons i x t=>
    let tag:=rawClosedUnary nodeTagPR n
    let arg:=rawClosedUnary nodeArgPR n
    let tail:=rawClosedUnary nodeTailPR n
    let z:=codedBranchInput k v
    let nv:=rawChooseLazy CN kt vt (NativeLongAsk.numeral 0)
    let highv:=rawChooseLazy CN kt (NativeLongAsk.numeral 0) vt
    have hnv:=branchInputNumRep k v kt vt hk hv
    have hhighv:=branchInputHighRep k v kt vt hk hv
    have codes:=rawNodeTags i x t
    have htag:=rawClosedUnaryRep nodeTagPR n _ hn
    have harg:=rawClosedUnaryRep nodeArgPR n _ hn
    have htail:=rawClosedUnaryRep nodeTailPR n _ hn
    rw [codes.1] at htag
    rw [codes.2.1] at harg
    rw [codes.2.2] at htail
    have hpos:code (.cons i x t)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
    unfold rawBranchBody
    apply chooseNumNonzero hn hpos
    cases t with
    | cons j y s=>
      have hp:code (.cons j y s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
      apply chooseNumNonzero htail hp
      have h:=htab.2 (code (.cons j y s)) (code_tail_lt _ _ _) (by simpa [uncode_code] using ha.2.2) tail htail
      have r:BranchRep C (.cons j y s) (.app tab tail):=by simpa [uncode_code,BranchRep] using h
      rw [branch]
      exact rawConsCodeRep _ _ _ i x (branch C (.cons j y s) z) htag harg (r.apply k v kt vt hk hv)
    | zero=>
      apply chooseNumZero htail
      cases x with
      | zero=>
        apply chooseNumZero harg
        obtain ⟨d,hm,hr⟩:=hi i ha.1 tag htag
        have hd:=hr.fields
        cases e:C.kind i with
        | zero=>
          have h:d.kindCode=0:=by simpa [DescriptorMatches,e] using hm.2
          have hkind:=hd.2.1
          rw [h] at hkind
          rw [branch,e]
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro _;exact canonicalNumRep 0
          · intro he;exact False.elim (he rfl)
        | succ μ=>
          have h:d.kindCode=1 ∧ d.prevCode=μ:=by simpa [DescriptorMatches,e] using hm.2
          have hkind:=hd.2.1
          rw [h.1] at hkind
          rw [branch,e]
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqNumChoose hkind (canonicalNumRep 1)
            · intro _;exact hhighv
            · intro he;exact False.elim (he rfl)
        | limit f=>
          have h:d.kindCode=2 ∧ d.childCode=f ∧ d.coverCode=q i:=by simpa [DescriptorMatches,e] using hm.2
          have hkind:=hd.2.1
          have hchild:=hd.2.2.2.1
          rw [h.1] at hkind
          rw [h.2.1] at hchild
          rw [branch,e]
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqNumChoose hkind (canonicalNumRep 1)
            · intro he;omega
            · intro _
              exact rawPrincipalRep _ _ (f z.numValue) .zero (hchild _ _ hnv) (canonicalNumRep 0)
      | cons j y s=>
        have hp:code (.cons j y s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
        apply chooseNumNonzero harg hp
        let x:=ParameterFreeReaders.Buchholz.Term.cons j y s
        have dh:=hdm x ha.2.1 arg harg
        let dd:=domain C x
        have hpair:=domainRepPair dh
        have hkind:=rawFstNumRep hpair
        have hμ:=rawSndNumRep hpair
        have h:=htab.2 (code x) (code_arg_lt _ _ _) (by simpa [uncode_code] using ha.2.1) arg harg
        have r:BranchRep C x (.app tab arg):=by simpa [uncode_code,BranchRep] using h
        have hordinary:=rawPrincipalRep tag _ i (branch C x z) htag (r.apply k v kt vt hk hv)
        rw [branch]
        change NumRep (code (match dd with
          | .empty=>.zero
          | .successor=>repeatRaw i (branch C x (.num 0)) (z.numValue+1)
          | .numeric=>principal i (branch C x z)
          | .high μ=>if I.before μ i then principal i (branch C x z) else
              principal i (branch C x (.high (Nat.rec (unit I) (fun _ y=>principal μ (branch C x (.high y))) z.numValue))))) _
        cases e:dd with
        | empty=>
          change NumRep (domainKindCode dd) _ at hkind
          rw [e] at hkind
          simp only [domainKindCode] at hkind
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro _;exact canonicalNumRep 0
          · intro he;exact False.elim (he rfl)
        | successor=>
          change NumRep (domainKindCode dd) _ at hkind
          rw [e] at hkind
          simp only [domainKindCode] at hkind
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqNumChoose hkind (canonicalNumRep 1)
            · intro _
              have hrep:=rawRepeatTermRep tag _ (rawSucc nv) i (code (branch C x (.num 0))) (z.numValue+1)
                htag (branchNumRep r.apply (canonicalNumRep 0)) (rawSuccRep nv hnv)
              rw [repeatCodeExact] at hrep
              exact hrep
            · intro he;exact False.elim (he rfl)
        | numeric=>
          change NumRep (domainKindCode dd) _ at hkind
          rw [e] at hkind
          simp only [domainKindCode] at hkind
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqNumChoose hkind (canonicalNumRep 1)
            · intro he;omega
            · intro _
              apply eqNumChoose hkind (canonicalNumRep 2)
              · intro _;exact hordinary
              · intro he;exact False.elim (he rfl)
        | high μ=>
          change NumRep (domainKindCode dd) _ at hkind
          change NumRep (domainTagCode dd) _ at hμ
          rw [e] at hkind hμ
          simp only [domainKindCode,domainTagCode] at hkind hμ
          apply eqNumChoose hkind (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqNumChoose hkind (canonicalNumRep 1)
            · intro he;omega
            · intro _
              apply eqNumChoose hkind (canonicalNumRep 2)
              · intro he;omega
              · intro _
                unfold rawBitIf
                have hvalid:=highTagValid C x ha.2.1 e
                have hcmp:=hc μ i hvalid ha.1 _ _ hμ htag
                cases h:I.before μ i
                · simp [h] at hcmp ⊢
                  exact chooseNumZero hcmp (rawDiagonalRep C x tag _ (.app tab arg) bottom nv i μ z.numValue
                    htag hμ hb hnv r.apply)
                · simp [h] at hcmp ⊢
                  exact chooseNumNonzero hcmp (by decide : 1≠0) hordinary

#print axioms rawBranchBodyRep
end NativeLongAsk.IterativeCollapseTerms
