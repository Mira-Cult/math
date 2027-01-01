import PALogic.NumericCheck.PACertificateExact

set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
attribute [local irreducible] rows step rule formHeightPR termHeightPR formSubPR safePR freePR

variable {k : Nat}
private theorem eval_termOK (a : PR k) (xs) : (termOK a).eval xs = unary termValidPR (a.eval xs) := by rw [termOK,runOne]
private theorem eval_formOK (a : PR k) (xs) : (formOK a).eval xs = unary formValidPR (a.eval xs) := by rw [formOK,runOne]
private theorem eval_subst (p x t : PR k) (xs) : (subst p x t).eval xs = test formSubPR (p.eval xs) (Aperture.Batch.encode (x.eval xs) (t.eval xs)) := by rw [subst,runTwo,runPair]
private theorem eval_safe (p x t : PR k) (xs) : (safe p x t).eval xs = test safePR (p.eval xs) (Aperture.Batch.encode (x.eval xs) (t.eval xs)) := by rw [safe,runTwo,runPair]
private theorem eval_fresh (p x : PR k) (xs) : (fresh p x).eval xs = if test freePR (p.eval xs) (x.eval xs)=0 then 1 else 0 := by rw [fresh,negBit,runChoose,runTwo,runConstant];rfl
private theorem eval_field (i tag : Nat) (w : Word) (s : Nat) :
    (fld i).eval (cons (Aperture.Batch.encode tag (pack w)) (cons s Fin.elim0)) = (w[i]?).getD 0 := fldExact _ _ _ _

private theorem leafHeight (p : Form) :
    (Aperture.Batch.encode 1 (formCode p))≠0 := by
  have h := encode_leLeft 1 (formCode p)
  omega

private theorem termReadback (p : Term) : (Aperture.Batch.decode (encodeTerm p)).2 = termCode p := by rw [encodeTerm,decoded]
private theorem formReadback (p : Form) : (Aperture.Batch.decode (encodeFormula p)).2 = formCode p := by rw [encodeFormula,decoded]

theorem k1Row (p q : Form) : unary rows (code (.k1 p q)) = Aperture.Batch.encode 1 (formCode (.k1 p q : Certificate).conclusion) := by
  rw [code,rowRule,rule,leaf,checkedExact]
  unfold test
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
    eval_formOK,eval_field,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formOKYes]
  simp only [imp,eval_bin,eval_raw,eval_field,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formReadback,runConstant,conclusion,formCode]
  rfl

private theorem eval_eqBit (a b : PR k) (xs) : (eqBit a b).eval xs = if a.eval xs=b.eval xs then 1 else 0 := by rw [eqBit,runEq,runConstant];rfl

private theorem freshExact (p : Form) (x : Nat) : test freePR (formCode p) x=0 ↔ x∉p.freeVars := by
  constructor
  · exact fun h hm => ((freeNonzero p x).mpr hm) h
  · intro hn
    by_cases h : test freePR (formCode p) x=0
    · exact h
    · exact False.elim (hn ((freeNonzero p x).mp h))

private theorem codePair (a b : Nat) : a < pack (a::b::[]) := by
  have h := encode_leLeft a (pack [b]);simp [pack] at *;omega

set_option linter.unusedSimpArgs false in
private theorem packedMemberStrict (w : Word) (a : Nat) (h : a∈w) : a < pack w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rw [pack]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le (encode_leLeft _ _)
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_of_le (encode_leRight _ _))

private theorem childRowExact (tag : Nat) (w : Word) (j : Nat) (h : j∈w) :
    ((unpack (pack (valueTable step (Aperture.Batch.encode tag (pack w)))))[Aperture.Batch.encode tag (pack w)-1-j]?).getD 0 = unary rows j :=
  priorRow _ _ (Nat.lt_of_lt_of_le (packedMemberStrict w j h) (encode_leRight _ _))

private theorem eval_proj0 (a b : Nat) : (PR.proj (0:Fin 2)).eval (cons a (cons b Fin.elim0))=a := rfl
private theorem eval_proj1 (a b : Nat) : (PR.proj (1:Fin 2)).eval (cons a (cons b Fin.elim0))=b := rfl
private theorem eval_zero {k : Nat} (xs : Fin k→Nat) : (PR.zero : PR k).eval xs=0 := rfl
private theorem secondValue (a b : Nat) : Fin.cases a (cons b Fin.elim0) (1:Fin 2)=b := rfl
private theorem safeZero (x : Nat) (p : Form) :
    test safePR (formCode p) (Aperture.Batch.encode x (Aperture.Batch.encode 1 0))≠0 ↔ SafeSubst x .zero p := safeNonzero x .zero p
private theorem safeSucc (x : Nat) (p : Form) :
    test safePR (formCode p) (Aperture.Batch.encode x (Aperture.Batch.encode 2 (Aperture.Batch.encode 0 x)))≠0 ↔ SafeSubst x (.succ (.var x)) p := safeNonzero x (.succ (.var x)) p
private theorem subZero (x : Nat) (p : Form) :
    test formSubPR (formCode p) (Aperture.Batch.encode x (Aperture.Batch.encode 1 0))=formCode (p.subst x .zero) := formSubExact p x .zero
private theorem subSucc (x : Nat) (p : Form) :
    test formSubPR (formCode p) (Aperture.Batch.encode x (Aperture.Batch.encode 2 (Aperture.Batch.encode 0 x)))=formCode (p.subst x (.succ (.var x)))  := formSubExact p x (.succ (.var x))

private theorem childField (tag : Nat) (w : Word) (j : Nat) (hj : j<w.length) :
    (lookupPrev (.proj (1:Fin 2)) (.proj 0) (fld j)).eval
      (cons (Aperture.Batch.encode tag (pack w)) (cons (pack (valueTable step (Aperture.Batch.encode tag (pack w)))) Fin.elim0)) = unary rows (w[j]?.getD 0) := by
  rw [lookupPrevExact,eval_field]
  change ((unpack (pack (valueTable step (Aperture.Batch.encode tag (pack w)))))[Aperture.Batch.encode tag (pack w)-1-w[j]?.getD 0]?).getD 0 = _
  apply childRowExact
  rw [List.getElem?_eq_getElem hj]
  exact List.getElem_mem _

-- This common rewrite list is used for every rule; unused entries vary with the rule.
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 100000 in
theorem canonicalRow (c : Certificate) (h : c.Valid) :
    unary rows c.code = Aperture.Batch.encode c.height (formCode c.conclusion) := by
  induction c with
  | mp p q a b ih jh =>
    rcases h with ⟨ha,hb,hp,hq⟩
    rw [code,rowRule,rule,checkedExact]
    unfold test
    have ea := childField 0 [encodeFormula p, encodeFormula q,code a,code b] 2 (by simp)
    have eb := childField 0 [encodeFormula p, encodeFormula q,code a,code b] 3 (by simp)
    change _ = unary rows (code a) at ea
    change _ = unary rows (code b) at eb
    rw [ih ha] at ea
    rw [jh hb] at eb
    have hpa : a.conclusion = .imp p q := hp
    have hpb : b.conclusion = p := hq
    rw [hpa] at ea;rw [hpb] at eb
    simp only [height,List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_formOK,eval_field,eval_raw,eval_ht,eval_eqBit,eval_max,runInc,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formOKYes,formReadback,imp,eval_bin,ea,eb,decoded,formCode,conclusion]
    have hA : a.height≠0 := by cases a <;> simp [height]
    have hB : b.height≠0 := by cases b <;> simp [height]
    simp [hA,hB]
  | gen x p a ih =>
    rcases h with ⟨ha,hp⟩
    rw [code,rowRule,rule,checkedExact]
    unfold test
    have ea := childField 1 [x,encodeFormula p,code a] 2 (by simp)
    change _ = unary rows (code a) at ea
    rw [ih ha,hp] at ea
    simp only [height,List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_formOK,eval_field,eval_raw,eval_ht,eval_eqBit,runInc,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formOKYes,formReadback,all,eval_bin,ea,decoded,formCode,conclusion]
    have hA : a.height≠0 := by cases a <;> simp [height]
    simp [hA]
  | _ =>
    rw [code,rowRule,rule,leaf,checkedExact]
    unfold test
    simp only [height,List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_termOK,eval_formOK,eval_field,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,termOKYes,formOKYes,
      eq,lt,imp,all,neg,disj,conj,iff,var,zero,succ,bin,tagged,runPair,runConstant,eval_raw,eval_ht,eval_fresh,eval_safe,eval_subst,termReadback,formReadback,termSubExact,formSubExact,formCode,termCode,conclusion,inductionAx,Form.iff,Form.or,Form.and]
    simp only [Valid] at h
    simp only [eval_zero,safeNonzero,freshExact,safeZero,safeSucc,subZero,subSucc,h, and_true,true_and,↓reduceIte,Nat.one_ne_zero] <;> try rfl
    try rfl

private theorem formCodeInj {p q : Form} (h : formCode p=formCode q) : p=q := by
  let n := max (formHeight p) (formHeight q)
  have hp := readForm_code p n (Nat.le_max_left _ _)
  have hq := readForm_code q n (Nat.le_max_right _ _)
  rw [h,hq] at hp
  exact Option.some.inj hp.symm

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 150000 in
theorem canonicalRejected (c : Certificate) (h : ¬c.Valid) : unary rows c.code=0 := by
  induction c with
  | mp p q a b ih jh =>
    rw [code,rowRule,rule,checkedExact]
    unfold test
    have ea := childField 0 [encodeFormula p, encodeFormula q,code a,code b] 2 (by simp)
    have eb := childField 0 [encodeFormula p, encodeFormula q,code a,code b] 3 (by simp)
    change _ = unary rows (code a) at ea
    change _ = unary rows (code b) at eb
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_formOK,eval_field,eval_raw,eval_ht,eval_eqBit,eval_max,runInc,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formOKYes,formReadback,imp,eval_bin,ea,eb]
    by_cases ha : a.Valid
    · by_cases hb : b.Valid
      · rw [canonicalRow _ ha,canonicalRow _ hb]
        simp only [decoded]
        have hpq : ¬ (formCode a.conclusion = formCode (.imp p q) ∧ formCode b.conclusion=formCode p) := by
          intro e
          exact h ⟨ha,hb,formCodeInj e.1,formCodeInj e.2⟩
        have hA : a.height≠0 := by cases a <;> simp [height]
        have hB : b.height≠0 := by cases b <;> simp [height]
        simp only [hA,hB,Nat.one_ne_zero,true_and,and_true]
        by_cases hp : formCode a.conclusion = Aperture.Batch.encode 3 (Aperture.Batch.encode (formCode p) (formCode q))
        · have hq : formCode b.conclusion≠formCode p := fun hq => hpq ⟨hp,hq⟩
          simp [hp,hq,hA,hB]
        · simp [hp,hA,hB]
      · rw [jh hb];have e : Aperture.Batch.decode 0=(0,0) := rfl; simp [e]
    · rw [ih ha];have e : Aperture.Batch.decode 0=(0,0) := rfl; simp [e]
  | gen x p a ih =>
    rw [code,rowRule,rule,checkedExact]
    unfold test
    have ea := childField 1 [x,encodeFormula p,code a] 2 (by simp)
    change _ = unary rows (code a) at ea
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_formOK,eval_field,eval_raw,eval_ht,eval_eqBit,runInc,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,formOKYes,formReadback,all,eval_bin,ea]
    by_cases ha : a.Valid
    · rw [canonicalRow _ ha]
      have hp : formCode a.conclusion≠formCode p := fun e=>h ⟨ha,formCodeInj e⟩
      simp [decoded,hp]
    · rw [ih ha];have e : Aperture.Batch.decode 0=(0,0) := rfl; simp [e]
  | _ =>
    simp only [Valid,not_true] at h <;> (rw [code,rowRule,rule,leaf,checkedExact]; unfold test; simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.forall_mem_cons,
      eval_termOK,eval_formOK,eval_field,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,termOKYes,formOKYes,
      eq,lt,imp,all,neg,disj,conj,iff,var,zero,succ,bin,tagged,runPair,runConstant,eval_raw,eval_ht,eval_fresh,eval_safe,eval_subst,termReadback,formReadback,termSubExact,formSubExact,formCode,termCode,conclusion,inductionAx,Form.iff,Form.or,Form.and,eval_zero]; simp [safeNonzero,freshExact,safeZero,safeSucc,subZero,subSucc,h])

#print axioms k1Row
#print axioms canonicalRow
#print axioms canonicalRejected
end PALogic.Spec.PA.Certificate.NumericalCheck
