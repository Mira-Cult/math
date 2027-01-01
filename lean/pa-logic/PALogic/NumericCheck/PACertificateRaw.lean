import PALogic.NumericCheck.PACertificateShape

/-! All-natural soundness and completeness for the exact PA certificate
checker, including rejected noncanonical heights and malformed syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
attribute [local irreducible] rows step rule formHeightPR termHeightPR formSubPR safePR freePR

private theorem reconstruct (ks : List Kind) (w : Word) (hl : w.length=ks.length)
    (h : ∀ j (hj:j<ks.length), ∃ v : Kind.Value ks[j], Kind.code ks[j] v = w[j]?.getD 0) :
    ∃ v : Values ks, valueCodes ks v=w := by
  induction ks generalizing w with
  | nil => cases w with
    | nil => exact ⟨(),rfl⟩
    | cons => simp at hl
  | cons k ks ih =>
    cases w with
    | nil => simp at hl
    | cons a w =>
      have hlen : w.length=ks.length := Nat.succ.inj hl
      obtain ⟨v,hv⟩ := h 0 (by simp)
      have hv' : k.code v=a := hv
      obtain ⟨u,hu⟩ := ih w hlen (fun j hj => h (j+1) (Nat.succ_lt_succ hj))
      exact ⟨(v,u),by rw [valueCodes,hv',hu]⟩

private theorem packedMemberStrict (w : Word) (a : Nat) (h : a∈w) : a < pack w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rw [pack]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le (encode_leLeft _ _)
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_of_le (encode_leRight _ _))

private theorem eval_field (i tag : Nat) (w : Word) (s : Nat) :
    (fld i).eval (cons (Aperture.Batch.encode tag (pack w)) (cons s Fin.elim0)) = (w[i]?).getD 0 := fldExact _ _ _ _

private theorem childField (tag : Nat) (w : Word) (j : Nat) (hj : j<w.length) :
    (lookupPrev (.proj (1:Fin 2)) (.proj 0) (fld j)).eval
      (cons (Aperture.Batch.encode tag (pack w)) (cons (pack (valueTable step (Aperture.Batch.encode tag (pack w)))) Fin.elim0)) = unary rows (w[j]?.getD 0) := by
  rw [lookupPrevExact,eval_field]
  change ((unpack (pack (valueTable step (Aperture.Batch.encode tag (pack w)))))[Aperture.Batch.encode tag (pack w)-1-w[j]?.getD 0]?).getD 0 = _
  apply priorRow
  apply Nat.lt_of_lt_of_le _ (encode_leRight _ _)
  apply packedMemberStrict
  rw [List.getElem?_eq_getElem hj]
  exact List.getElem_mem _

/-- Positive result at ANY natural code yields an actual source certificate,
its validity, and the exact row. This is the malformed-input converse. -/
theorem rowSound (n : Nat) (h : unary rows n≠0) :
    ∃ c : Certificate, c.code=n ∧ c.Valid ∧ unary rows n=Aperture.Batch.encode c.height (formCode c.conclusion) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let tag := (Aperture.Batch.decode n).1
    let w := unpack (Aperture.Batch.decode n).2
    have en : n=Aperture.Batch.encode tag (pack w) := by
      change n=Aperture.Batch.encode (Aperture.Batch.decode n).1 (pack (unpack (Aperture.Batch.decode n).2))
      rw [pack_unpack,encoded]
    have hrow : test (rule tag) (Aperture.Batch.encode tag (pack w)) (pack (valueTable step (Aperture.Batch.encode tag (pack w))))≠0 := by
      rw [←rowRule,←en];exact h
    obtain ⟨htag,hlen,hfields⟩ := ruleShape tag w _ hrow
    have fields (j : Nat) (hj : j<(shape tag).length) :
        ∃ v : Kind.Value (shape tag)[j], Kind.code (shape tag)[j] v=w[j]?.getD 0 := by
      have hgj := hfields j hj
      have hwj : j<w.length := by omega
      generalize (shape tag)[j] = k at hgj ⊢
      cases k with
      | num => exact ⟨w[j]?.getD 0,rfl⟩
      | term =>
        unfold test guardKind termOK at hgj
        rw [runOne,eval_field] at hgj
        exact (termOKNonzero _).mp hgj
      | form =>
        unfold test guardKind formOK at hgj
        rw [runOne,eval_field] at hgj
        exact (formOKNonzero _).mp hgj
      | proof =>
        unfold test guardKind at hgj
        rw [eval_ht,childField _ _ _ hwj] at hgj
        have hlt : w[j]?.getD 0<n := by
          rw [en]
          apply Nat.lt_of_lt_of_le _ (encode_leRight _ _)
          apply packedMemberStrict
          rw [List.getElem?_eq_getElem hwj];exact List.getElem_mem _
        have hpos : unary rows (w[j]?.getD 0)≠0 := by
          intro hz;apply hgj;rw [hz];rfl
        obtain ⟨c,hc,_,_⟩ := ih _ hlt hpos
        exact ⟨c,hc⟩
    obtain ⟨v,hv⟩ := reconstruct (shape tag) w hlen fields
    let c := assemble tag v
    have hc : c.code=n := by
      change (assemble tag v).code=n
      rw [assembleExact tag htag,hv,←en]
    have hvalid : c.Valid := by
      by_cases H : c.Valid
      · exact H
      · exact False.elim (h (hc ▸ canonicalRejected c H))
    exact ⟨c,hc,hvalid,hc ▸ canonicalRow c hvalid⟩

private theorem formCodeInj {p q : Form} (h : formCode p=formCode q) : p=q := by
  let n := max (formHeight p) (formHeight q)
  have hp := readForm_code p n (Nat.le_max_left _ _)
  have hq := readForm_code q n (Nat.le_max_right _ _)
  rw [h,hq] at hp
  exact Option.some.inj hp.symm

private theorem checkedMeaning (p f : Nat) : test checkedPR p f=1 ↔
    (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1≠0 ∧
    (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1=(Aperture.Batch.decode p).1 ∧
    unary formValidPR f≠0 ∧
    (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).2=(Aperture.Batch.decode f).2 := by
  unfold checkedPR test
  rw [allBitsExact]
  simp only [List.forall_mem_cons,eval_ht,eqBit,runEq,runConstant,formOK,runOne,eval_raw]
  change (if (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1≠0 ∧
    (if (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1=(Aperture.Batch.decode p).1 then (1:Nat) else 0)≠0 ∧
    unary formValidPR f≠0 ∧
    (if (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).2=(Aperture.Batch.decode f).2 then (1:Nat) else 0)≠0 ∧
    (∀ x : PR 2, x∈([] : List (PR 2)) → x.eval (cons p (cons f Fin.elim0))≠0)
    then 1 else 0)=1 ↔ _
  simp only [List.not_mem_nil,false_implies,implies_true,and_true]
  by_cases h₁ : (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1≠0
  · by_cases h₂ : (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).1=(Aperture.Batch.decode p).1
    · by_cases h₃ : unary formValidPR f≠0
      · by_cases h₄ : (Aperture.Batch.decode (unary rows (Aperture.Batch.decode p).2)).2=(Aperture.Batch.decode f).2 <;> simp [h₂,h₃,h₄]
      · simp [h₂,h₃]
    · simp [h₁,h₂]
  · simp [h₁]

theorem checkedExactRaw (p f : Nat) : test checkedPR p f=1 ↔
    ∃ c : Certificate, ∃ q : Form, c.encode=p ∧ encodeFormula q=f ∧ c.Accepts q := by
  rw [checkedMeaning]
  constructor
  · rintro ⟨hn,hh,hf,hq⟩
    have hp : unary rows (Aperture.Batch.decode p).2≠0 := by intro hz;apply hn;rw [hz];rfl
    obtain ⟨c,hc,hvalid,hr⟩ := rowSound _ hp
    obtain ⟨q,hq'⟩ := (formOKNonzero _).mp hf
    rw [hr,decoded] at hh hq
    change c.height=(Aperture.Batch.decode p).1 at hh
    change formCode c.conclusion=(Aperture.Batch.decode f).2 at hq
    have hc' : c.encode=p := by rw [Certificate.encode,hc,hh];exact encoded p
    have hcon : c.conclusion=q := by apply formCodeInj;rw [hq,← hq',encodeFormula,decoded]
    exact ⟨c,q,hc',hq',⟨hvalid,hcon⟩⟩
  · rintro ⟨c,q,rfl,rfl,hv,hq⟩
    rw [Certificate.encode,encodeFormula,decoded,decoded,canonicalRow c hv,decoded,hq]
    exact ⟨by cases c <;> simp [height],rfl,(formOKNonzero _).mpr ⟨q,rfl⟩,rfl⟩

#print axioms rowSound
#print axioms checkedExactRaw
end PALogic.Spec.PA.Certificate.NumericalCheck
