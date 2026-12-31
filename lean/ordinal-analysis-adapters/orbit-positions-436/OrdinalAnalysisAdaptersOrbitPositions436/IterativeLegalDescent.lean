import OrdinalAnalysisAdaptersOrbitPositions436.IterativeLegalHelpers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def LegalInput (I:Index):BranchInput→Prop
 | .num _=>True
 | .high z=>rawLegal I z=true

theorem branchGenBound {I:Index}(C:CoherentTags I)(e:Encoding I){a:RawTerm}
    (ha:rawLabels I a){z:BranchInput}(hz:BranchAdmits I (domain C a) z)
    (i:Nat)(hga:generatorsBelow I i a)
    (hgz:∀ y∈generators I i (inputTerm I z),rawBefore I y (branch C a z)=true):
    generatorsBelow I i (branch C a z):=
  transferGeneratorBound e ha (branchLabels C a ha z hz) (inputLabels C hz)
    (branchTransfer C e a ha z hz) i hga hgz

/-- Full legal-descent invariant for the collapsed-high iteration, with
the recursive legality of the proper argument supplied as IH. -/
theorem highLegalLoop {I:Index}(C:CoherentTags I)(e:Encoding I)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLegal I a=true)
    (hd:domain C a=.high μ)(hmi:I.before μ i=false)
    (hga:generatorsBelow I i a)
    (sub:∀ x,BranchAdmits I (.high μ) (.high x)→rawLegal I x=true→
      rawLegal I (branch C a (.high x))=true)
    (n:Nat):
    rawLegal I (highSequence C a μ n)=true∧
    rawLegal I (highChild C a μ n)=true∧
    generatorsBelow I i (highChild C a μ n):=by
  have haL:=rawLegalLabels _ ha
  have hm:=highTagValid C a haL hd
  have im:i=μ∨I.before i μ=true:=by
    rcases tagTri e hi hm with h|h|h
    · exact .inr h
    · exact .inl h
    · rw [hmi] at h;cases h
  have seqA (n:Nat):BranchAdmits I (.high μ) (.high (highSequence C a μ n)):=
    highSequenceAdmitted C a haL hd n
  have childNZ (n:Nat):highChild C a μ n≠.zero:=
    highNonzero C a hd (highSequenceNonzero C a μ n)
  have fromTransfer (n:Nat)
      (h:∀ y∈generators I i (highSequence C a μ n),rawBefore I y (highChild C a μ n)=true):
      generatorsBelow I i (highChild C a μ n):=by
    apply branchGenBound C e haL (z:=.high (highSequence C a μ n))
    · rw [hd];exact seqA n
    · exact hga
    · exact h
  induction n with
  | zero=>
    have hz:rawLegal I (highSequence C a μ 0)=true:=legalZeroPrincipal C.bottomValid
    have hchild:=sub _ (seqA 0) hz
    refine ⟨hz,hchild,fromTransfer 0 ?_⟩
    intro y hy
    have q:=principalZeroGen I.bottom i hy
    subst y
    exact zeroLt I (childNZ 0)
  | succ n ih=>
    have hchildL:=rawLegalLabels _ ih.2.1
    have hmGen:generatorsBelow I μ (highChild C a μ n):=fun x hx=>
      ih.2.2 x (generatorThreshold e hi hm im _ hchildL hx)
    have hx:rawLegal I (highSequence C a μ (n+1))=true:=
      legalPrincipal hm ih.2.1 hmGen
    have hchild:=sub _ (seqA (n+1)) hx
    refine ⟨hx,hchild,fromTransfer (n+1) ?_⟩
    intro y hy
    change y∈generators I i (principal μ (highChild C a μ n)) at hy
    by_cases hh:I.before μ i=true
    · rw [hmi] at hh;cases hh
    · simp only [principal,generators,hh,Bool.false_eq_true,ite_false,List.append_nil,List.mem_cons] at hy
      rcases hy with rfl|hy
      · exact highChildStrict C a haL hd n
      · exact rawTrans e (generatorLabels i _ hchildL hy) hchildL
          (highChildLabels C a haL hd (n+1)) (ih.2.2 y hy)
          (highChildStrict C a haL hd n)

/-- Full legal descent for the paper's genuinely iterative rule (4.4).
The high input is an arbitrary legal raw term in the whole indicated
outer class. Numerical inputs need no extra premise. -/
theorem legalBranch {I:Index}(C:CoherentTags I)(e:Encoding I)
    (t:RawTerm)(ht:rawLegal I t=true)(z:BranchInput)
    (hz:BranchAdmits I (domain C t) z)(hl:LegalInput I z):
    rawLegal I (branch C t z)=true:=by
  induction t generalizing z with
  | zero=>exact False.elim hz
  | cons i a t ia it=>
    obtain ⟨hi,ha,ht,hga,hh⟩:=legalParts ht
    have haL:=rawLegalLabels _ ha
    cases t with
    | cons j b t=>
      rw [branch]
      have hchild:=it ht z hz hl
      exact legalMake hi ha hchild hga
        (headPreserve e hi haL (rawLegalLabels _ ht) (rawLegalLabels _ hchild)
          hh (branchStrict C e _ (rawLegalLabels _ ht) z hz))
    | zero=>
      cases a with
      | zero=>
        rw [branch]
        cases h:C.kind i with
        | zero=>rfl
        | succ μ=>
          rw [domain,h] at hz
          cases z with
          | num n=>exact False.elim hz
          | high z=>exact hl
        | limit f=>exact legalZeroPrincipal (C.limitValid _ _ hi h _).1
      | cons j b t=>
        rw [domain] at hz
        rw [branch]
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse,BranchAdmits] at hz
        | successor=>
          have h0:BranchAdmits I (domain C (.cons j b t)) (.num 0):=by rw [h];rfl
          have hchild:=ia ha (.num 0) h0 trivial
          apply legalRepeat e hi hchild
          apply branchGenBound C e haL h0 i hga
          intro x hx;cases hx
        | numeric=>
          have hz':BranchAdmits I (domain C (.cons j b t)) z:=by simpa [h,Domain.collapse] using hz
          cases z with
          | high z=>rw [h] at hz';exact False.elim hz'
          | num n=>
            apply legalPrincipal hi (ia ha _ hz' hl)
            apply branchGenBound C e haL hz' i hga
            intro x hx
            have q:=numeralGens i n hx
            subst x
            exact zeroLt I (numericNonzero C _ h n)
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp only [hb,ite_true]
            have hz':BranchAdmits I (domain C (.cons j b t)) z:=by simpa [h,Domain.collapse,hb] using hz
            cases z with
            | num n=>rw [h] at hz';exact False.elim hz'
            | high z=>
              apply legalPrincipal hi (ia ha _ hz' hl)
              apply branchGenBound C e haL hz' i hga
              have hm:=highTagValid C _ haL h
              rw [h] at hz'
              have hgen:=generatorsBoundEmpty e hi hm hb z hz'.1 hz'.2
              intro x hx
              change x∈generators I i z at hx
              rw [hgen] at hx;cases hx
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hb
            simp only [hf,ite_false,Bool.false_eq_true]
            have loop:=highLegalLoop C e hi ha h hf hga
              (fun x hx hlegal=>ia ha (.high x) (by simpa [h] using hx) hlegal)
              z.numValue
            exact legalPrincipal hi loop.2.1 loop.2.2

#print axioms highLegalLoop
#print axioms legalBranch
end NativeLongAsk.OrderSemantic.OrbitPosition
