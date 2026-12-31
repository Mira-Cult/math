import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericEncode
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeRules
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeMonotone
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_arg_lt code_tail_lt)
open Aperture.Bridge Aperture.Code

def domainKindCode : Domain→Nat
  | .empty=>0 | .successor=>1 | .numeric=>2 | .high _=>3
def domainTagCode : Domain→Nat
  | .high μ=>μ | _=>0
def DomainValue (d : Domain) (v : Term) : Prop := PairNumValue (domainKindCode d) (domainTagCode d) v
def DomainRep (d : Domain) (t : Term) : Prop := AnswerRep DomainValue d t

theorem domainPairRep (d : Domain) (x y : Term) (hx : NumRep (domainKindCode d) x) (hy : NumRep (domainTagCode d) y) :
    DomainRep d (rawPairCN x y) := by
  obtain ⟨v,hv,hr⟩:=rawPairNumRep hx hy
  exact ⟨v,hv,hr.1,hr⟩

theorem domainRepPair {d : Domain} {t : Term} (h : DomainRep d t) :
    PairNumRep (domainKindCode d) (domainTagCode d) t := by
  obtain ⟨v,hv,_,hr⟩:=h
  exact ⟨v,hv,hr⟩

theorem chooseAnswerZero {X : Type} {R : X→Term→Prop} {x : X} {A : Ty} {n z s : Term}
    (hn : NumRep 0 n) (hz : AnswerRep R x z) : AnswerRep R x (rawChooseLazy A n z s) := by
  have e:=rawChooseLazyRun A n z s hn
  simp at e
  exact answerPrefix e hz

theorem chooseAnswerNonzero {X : Type} {R : X→Term→Prop} {x : X} {A : Ty} {n z s : Term} {k : Nat}
    (hn : NumRep k n) (hk : k≠0) (hs : AnswerRep R x s) : AnswerRep R x (rawChooseLazy A n z s) := by
  have e:=rawChooseLazyRun A n z s hn
  rw [ite_eq_right hk] at e
  exact answerPrefix e hs

theorem eqAnswer {X : Type} {R : X→Term→Prop} {x : X} {A : Ty} {a b y n : Term} {i j : Nat}
    (ha : NumRep i a) (hb : NumRep j b) (h : i=j→AnswerRep R x y) (hn : i≠j→AnswerRep R x n) :
    AnswerRep R x (rawEqIf A a b y n) := by
  unfold rawEqIf
  by_cases e:i=j
  · exact chooseAnswerZero (by simpa [e] using rawEqZeroRep a b ha hb) (h e)
  · exact chooseAnswerNonzero (by simpa [e] using rawEqZeroRep a b ha hb) (by decide : 1≠0) (hn e)

theorem domainEmptyRep : DomainRep .empty rawDomainEmpty :=
  domainPairRep .empty _ _ (canonicalNumRep 0) (canonicalNumRep 0)
theorem domainNumericRep : DomainRep .numeric rawDomainNumeric :=
  domainPairRep .numeric _ _ (canonicalNumRep 2) (canonicalNumRep 0)

def DescriptorMatches {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (i : Nat) (d : Decorated) : Prop :=
  d.tag=i ∧
  match C.kind i with
  | .zero=>d.kindCode=0
  | .succ μ=>d.kindCode=1 ∧ d.prevCode=μ
  | .limit f=>d.kindCode=2 ∧ d.childCode=f ∧ d.coverCode=q i

def IndexDescRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (idx : Term) : Prop :=
  ∀ i, I.valid i=true → ∀ t, NumRep i t →
    ∃ d, DescriptorMatches C q i d ∧ DescRep d (rawTagDescriptor g (.app idx t))

def IndexCmpRep (I : Index) (cmp : Term) : Prop :=
  ∀ i j,I.valid i=true→I.valid j=true→∀ t u,NumRep i t→NumRep j u→NumRep (I.before i j).toNat (.app (.app cmp t) u)

theorem rawNodeTags (i : Nat) (a b : RawTerm) :
    unary nodeTagPR (code (.cons i a b))=i ∧
    unary nodeArgPR (code (.cons i a b))=code a ∧
    unary nodeTailPR (code (.cons i a b))=code b := by
  have oneEq (p q : PR 1) (n : Nat) : unary (one p q) n=unary p (unary q n) :=
    runOne p q (cons n Fin.elim0)
  have projEq (n : Nat) : unary (.proj 0) n=n:=rfl
  simp [nodeTagPR,nodeArgPR,nodeTailPR,oneEq,projEq,runFirst,runSecond,runPred,
    ParameterFreeReaders.Buchholz.code,Aperture.Batch.decoded]

theorem rawDomainEntryRep {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat)
    (g : Nat) (idx cmp n tab : Term) (a : RawTerm)
    (ha : rawLabels I a) (hn : NumRep (code a) n)
    (hi : IndexDescRep C q g idx) (hc : IndexCmpRep I cmp)
    (htab : PartialLookupRep DomainValue (fun i=>rawLabels I (uncode i))
      (fun i=>domain C (uncode i)) (code a) tab) :
    DomainRep (domain C a) (rawDomainEntry g idx cmp n tab) := by
  cases a with
  | zero=>
    unfold rawDomainEntry
    exact chooseAnswerZero hn domainEmptyRep
  | cons i x t=>
    let tag:=rawClosedUnary nodeTagPR n
    let arg:=rawClosedUnary nodeArgPR n
    let tail:=rawClosedUnary nodeTailPR n
    have codes:=rawNodeTags i x t
    have htag:=rawClosedUnaryRep nodeTagPR n _ hn
    have harg:=rawClosedUnaryRep nodeArgPR n _ hn
    have htail:=rawClosedUnaryRep nodeTailPR n _ hn
    rw [codes.1] at htag
    rw [codes.2.1] at harg
    rw [codes.2.2] at htail
    have hpos:code (.cons i x t)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
    unfold rawDomainEntry
    apply chooseAnswerNonzero hn hpos
    cases t with
    | cons j y s =>
      have hp:code (.cons j y s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
      apply chooseAnswerNonzero htail hp
      have h:=htab.2 (code (.cons j y s)) (code_tail_lt _ _ _) (by simpa [uncode_code] using ha.2.2) tail htail
      simpa [uncode_code,domain] using h
    | zero=>
      apply chooseAnswerZero htail
      cases x with
      | zero=>
        apply chooseAnswerZero harg
        obtain ⟨d,hm,hr⟩:=hi i ha.1 tag htag
        let ds:=rawTagDescriptor g (.app idx tag)
        have hv:=hr.fields
        cases h:C.kind i with
        | zero=>
          have e:d.kindCode=0:=by simpa [DescriptorMatches,h] using hm.2
          have hk:=hv.2.1
          rw [e] at hk
          unfold domain
          rw [h]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro _;exact domainPairRep .successor _ _ (canonicalNumRep 1) (canonicalNumRep 0)
          · intro hne;exact False.elim (hne rfl)
        | succ μ=>
          have e:d.kindCode=1 ∧ d.prevCode=μ:=by simpa [DescriptorMatches,h] using hm.2
          have hk:=hv.2.1
          have hp:=hv.2.2.1
          rw [e.1] at hk
          rw [e.2] at hp
          unfold domain
          rw [h]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqAnswer hk (canonicalNumRep 1)
            · intro _;exact domainPairRep (.high μ) _ _ (canonicalNumRep 3) hp
            · intro hne;exact False.elim (hne rfl)
        | limit f=>
          have e:d.kindCode=2:=by
            have r:d.kindCode=2 ∧ d.childCode=f ∧ d.coverCode=q i:=by simpa [DescriptorMatches,h] using hm.2
            exact r.1
          have hk:=hv.2.1
          rw [e] at hk
          unfold domain
          rw [h]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqAnswer hk (canonicalNumRep 1)
            · intro he;omega
            · intro _;exact domainNumericRep
      | cons j y s=>
        have hp:code (.cons j y s)≠0:=by simp [ParameterFreeReaders.Buchholz.code]
        apply chooseAnswerNonzero harg hp
        let dd:=domain C (.cons j y s)
        have r:=htab.2 (code (.cons j y s)) (code_arg_lt _ _ _) (by simpa [uncode_code] using ha.2.1) arg harg
        have hrep : DomainRep dd (.app tab arg) := by simpa [uncode_code,DomainRep,dd] using r
        have hp' := domainRepPair hrep
        have hk:=rawFstNumRep hp'
        have hm:=rawSndNumRep hp'
        change DomainRep (dd.collapse I i) _
        cases e:dd with
        | empty=>
          rw [e] at hk
          simp only [domainKindCode] at hk
          rw [Domain.collapse]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro _;exact domainEmptyRep
          · intro he;exact False.elim (he rfl)
        | successor=>
          rw [e] at hk
          simp only [domainKindCode] at hk
          rw [Domain.collapse]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqAnswer hk (canonicalNumRep 3)
            · intro he;omega
            · intro _;exact domainNumericRep
        | numeric=>
          rw [e] at hk
          simp only [domainKindCode] at hk
          rw [Domain.collapse]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqAnswer hk (canonicalNumRep 3)
            · intro he;omega
            · intro _;exact domainNumericRep
        | high μ=>
          rw [e] at hk hm hrep
          simp only [domainKindCode,domainTagCode] at hk hm
          rw [Domain.collapse]
          apply eqAnswer hk (canonicalNumRep 0)
          · intro he;omega
          · intro _
            apply eqAnswer hk (canonicalNumRep 3)
            · intro _
              unfold rawBitIf
              have hvalid:=highTagValid C (.cons j y s) ha.2.1 e
              have hcmp:=hc μ i hvalid ha.1 _ _ hm htag
              cases h:I.before μ i
              · simp [h] at hcmp ⊢
                exact chooseAnswerZero hcmp domainNumericRep
              · simp [h] at hcmp ⊢
                exact chooseAnswerNonzero hcmp (by decide : 1≠0) hrep
            · intro he;exact False.elim (he rfl)

#print axioms rawDomainEntryRep
end NativeLongAsk.IterativeCollapseTerms
