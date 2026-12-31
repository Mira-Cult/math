import L2LogicMathlib436.TermNumeric
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA

def formStep (_u : Unit) (n : Nat) (l : List Nat) : Nat :=
  let a := (unpair n).1
  let b := (unpair n).2
  let c := (unpair b).1
  let d := (unpair b).2
  let pr := previous 0 n l
  if a=0 ∨ a=1 then joinHeight (termHeightCode c) (termHeightCode d)
  else if a=2 then liftHeight (termHeightCode c)
  else if a=3 then joinHeight (pr c) (pr d)
  else if a=4 then liftHeight (pr b)
  else if a=5 ∨ a=6 then liftHeight (pr d)
  else 0

theorem formStep_prim : Primrec (fun p : Unit × Nat × List Nat => formStep p.1 p.2.1 p.2.2) := by
  let N : Primrec (fun p : Unit × Nat × List Nat=>p.2.1) := Primrec.fst.comp Primrec.snd
  let L : Primrec (fun p : Unit × Nat × List Nat=>p.2.2) := Primrec.snd.comp Primrec.snd
  let A : Primrec (fun p : Unit × Nat × List Nat=>(unpair p.2.1).1) := Primrec.fst.comp (unpair_prim.comp N)
  let B : Primrec (fun p : Unit × Nat × List Nat=>(unpair p.2.1).2) := Primrec.snd.comp (unpair_prim.comp N)
  let C := Primrec.fst.comp (unpair_prim.comp B)
  let D := Primrec.snd.comp (unpair_prim.comp B)
  have back (f : Unit × Nat × List Nat→Nat) (hf : Primrec f) :
    Primrec (fun p=>previous 0 p.2.1 p.2.2 (f p)) :=
    (previous_prim 0).comp (N.pair (L.pair hf))
  apply Primrec.ite ((Primrec.eq.comp A (Primrec.const 0)).or (Primrec.eq.comp A (Primrec.const 1)))
  · exact joinHeight_prim.comp (termHeightCode_prim.comp C) (termHeightCode_prim.comp D)
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 2))
  · exact liftHeight_prim.comp (termHeightCode_prim.comp C)
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 3))
  · exact joinHeight_prim.comp (back _ C) (back _ D)
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 4))
  · exact liftHeight_prim.comp (back _ B)
  apply Primrec.ite ((Primrec.eq.comp A (Primrec.const 5)).or (Primrec.eq.comp A (Primrec.const 6))) _ (Primrec.const 0)
  exact liftHeight_prim.comp (back _ D)

def formHeightCode (n : Nat) := courseValue formStep () n

theorem formHeightCode_prim : Primrec formHeightCode :=
  (courseValue_prim formStep formStep_prim).comp (Primrec.const ()) Primrec.id

theorem formHeight_pos (p : L2.Form) : 0<formHeight p := by cases p <;> simp [formHeight]

theorem liftHeight_pos {a : Nat} (h : 0<a) : liftHeight a=a+1 := by simp [liftHeight,Nat.ne_of_gt h]
theorem joinHeight_pos {a b : Nat} (ha : 0<a) (hb : 0<b) : joinHeight a b=max a b+1 := by simp [joinHeight,Nat.ne_of_gt ha,Nat.ne_of_gt hb]

theorem formHeightCode_code (p : L2.Form) : formHeightCode (formCode p)=formHeight p := by
  induction p with
  | eq t u =>
    simp [formHeightCode,courseValue,formStep,formCode,termHeightCode_code,formHeight,joinHeight_pos (termHeight_pos _) (termHeight_pos _)]
  | lt t u =>
    simp [formHeightCode,courseValue,formStep,formCode,termHeightCode_code,formHeight,joinHeight_pos (termHeight_pos _) (termHeight_pos _)]
  | mem t X =>
    simp [formHeightCode,courseValue,formStep,formCode,termHeightCode_code,formHeight,liftHeight_pos (termHeight_pos _)]
  | imp p q ih jh =>
    change formStep () (pair 3 (pair (formCode p) (formCode q))) (courseTable formStep () (pair 3 (pair (formCode p) (formCode q))))=_
    simp only [formStep,unpair_pair,Nat.reduceEqDiff,false_or,↓reduceIte]
    have h := pair_left_lt 3 (pair (formCode p) (formCode q)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change joinHeight (formHeightCode (formCode p)) (formHeightCode (formCode q))=_
    rw [ih,jh,joinHeight_pos (formHeight_pos _) (formHeight_pos _)]
    rfl
  | neg p ih =>
    change formStep () (pair 4 (formCode p)) (courseTable formStep () (pair 4 (formCode p)))=_
    simp only [formStep,unpair_pair,Nat.reduceEqDiff,false_or,↓reduceIte]
    rw [previous_correct _ _ _ _ _ (pair_left_lt 4 _ (by decide))]
    change liftHeight (formHeightCode (formCode p))=_
    rw [ih,liftHeight_pos (formHeight_pos _)]
    rfl
  | all0 x p ih =>
    change formStep () (pair 5 (pair x (formCode p))) (courseTable formStep () (pair 5 (pair x (formCode p))))=_
    simp only [formStep,unpair_pair,Nat.reduceEqDiff,false_or,↓reduceIte,true_or]
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt (pair_left_lt 5 _ (by decide)))]
    change liftHeight (formHeightCode (formCode p))=_
    rw [ih,liftHeight_pos (formHeight_pos _)]
    rfl
  | all1 X p ih =>
    change formStep () (pair 6 (pair X (formCode p))) (courseTable formStep () (pair 6 (pair X (formCode p))))=_
    simp only [formStep,unpair_pair,Nat.reduceEqDiff,false_or,↓reduceIte]
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt (pair_left_lt 6 _ (by decide)))]
    change liftHeight (formHeightCode (formCode p))=_
    rw [ih,liftHeight_pos (formHeight_pos _)]
    rfl

#print axioms formHeightCode_prim
#print axioms formHeightCode_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA

theorem formHeightCode_valid (n : Nat) : formHeightCode n≠0 ↔ ∃ p : L2.Form, formCode p=n := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro good
      cases e : unpair n with
      | mk a b =>
        have en : pair a b=n := by
          have h:=Aperture.Batch.encoded n
          rw [show Aperture.Batch.decode n=(a,b) from e] at h
          exact h
        let c:Nat := (unpair b).1
        let d:Nat := (unpair b).2
        have ec : pair c d=b := Aperture.Batch.encoded b
        have cb : c≤b := ec ▸ (pair_bounds c d).1
        have db : d≤b := ec ▸ (pair_bounds c d).2
        have spec : formHeightCode n =
            if a=0 ∨ a=1 then joinHeight (termHeightCode c) (termHeightCode d)
            else if a=2 then liftHeight (termHeightCode c)
            else if a=3 then joinHeight (previous 0 n (courseTable formStep () n) c)
              (previous 0 n (courseTable formStep () n) d)
            else if a=4 then liftHeight (previous 0 n (courseTable formStep () n) b)
            else if a=5 ∨ a=6 then liftHeight (previous 0 n (courseTable formStep () n) d)
            else 0 := by
          unfold formHeightCode courseValue formStep
          simp only [← en,unpair_pair]
          rfl
        rw [spec] at good
        have joinNZ {x y : Nat} (h : joinHeight x y≠0) : x≠0 ∧ y≠0 := by
          constructor
          · intro eq; simp [joinHeight,eq] at h
          · intro eq; simp [joinHeight,eq] at h
        have liftNZ {x : Nat} (h : liftHeight x≠0) : x≠0 := by intro eq; simp [liftHeight,eq] at h
        by_cases h01 : a=0 ∨ a=1
        · have h := joinNZ (by simpa only [h01,↓reduceIte] using good)
          obtain ⟨t,et⟩ := (termHeightCode_valid _).mp h.1
          obtain ⟨u,eu⟩ := (termHeightCode_valid _).mp h.2
          rcases h01 with rfl|rfl
          · exact ⟨.eq t u,by simp only [formCode,et,eu]; rw [ec,en]⟩
          · exact ⟨.lt t u,by simp only [formCode,et,eu]; rw [ec,en]⟩
        by_cases h2 : a=2
        · subst a
          have h := liftNZ (by simpa only [h01,↓reduceIte] using good)
          obtain ⟨t,et⟩ := (termHeightCode_valid _).mp h
          exact ⟨.mem t d,by simp only [formCode,et]; rw [ec,en]⟩
        by_cases h3 : a=3
        · subst a
          have hb : b<n := en ▸ pair_left_lt 3 b (by decide)
          rw [previous_correct _ _ _ _ _ (cb.trans_lt hb),previous_correct _ _ _ _ _ (db.trans_lt hb)] at good
          have j : joinHeight (formHeightCode c) (formHeightCode d)≠0 := by
            simpa only [formHeightCode,h01,h2,↓reduceIte] using good
          obtain ⟨p,ep⟩:=ih c (cb.trans_lt hb) (joinNZ j).1
          obtain ⟨q,eq⟩:=ih d (db.trans_lt hb) (joinNZ j).2
          exact ⟨.imp p q,by simp only [formCode,ep,eq]; rw [ec,en]⟩
        by_cases h4 : a=4
        · subst a
          have hb : b<n := en ▸ pair_left_lt 4 b (by decide)
          rw [previous_correct _ _ _ _ _ hb] at good
          have j : liftHeight (formHeightCode b)≠0 := by simpa only [formHeightCode,h01,h2,h3,↓reduceIte] using good
          obtain ⟨p,ep⟩:=ih b hb (liftNZ j)
          exact ⟨.neg p,by simp [formCode,ep,en]⟩
        by_cases h56 : a=5 ∨ a=6
        · have hb : b<n := en ▸ pair_left_lt a b (by omega)
          rw [previous_correct _ _ _ _ _ (db.trans_lt hb)] at good
          have j : liftHeight (formHeightCode d)≠0 := by simpa only [formHeightCode,h01,h2,h3,h4,h56,↓reduceIte] using good
          obtain ⟨p,ep⟩:=ih d (db.trans_lt hb) (liftNZ j)
          rcases h56 with rfl|rfl
          · exact ⟨.all0 c p,by simp only [formCode,ep]; rw [ec,en]⟩
          · exact ⟨.all1 c p,by simp only [formCode,ep]; rw [ec,en]⟩
        · simp [h01,h2,h3,h4,h56] at good
  · rintro ⟨p,rfl⟩
    rw [formHeightCode_code]
    exact Nat.ne_of_gt (formHeight_pos _)

def canonicalFormulaCode (n : Nat) : Bool :=
  decide (formHeightCode (unpair n).2≠0 ∧ formHeightCode (unpair n).2=(unpair n).1)

theorem canonicalFormulaCode_prim : Primrec canonicalFormulaCode :=
  ((Primrec.eq.comp (formHeightCode_prim.comp (Primrec.snd.comp unpair_prim)) (Primrec.const 0)).not.and
    (Primrec.eq.comp (formHeightCode_prim.comp (Primrec.snd.comp unpair_prim)) (Primrec.fst.comp unpair_prim))).decide

theorem canonicalFormulaCode_exact (n : Nat) :
    canonicalFormulaCode n=true ↔ ∃ p, decodeFormula n=some p := by
  constructor
  · intro h
    have h' : formHeightCode (unpair n).2≠0 ∧ formHeightCode (unpair n).2=(unpair n).1 := by simpa [canonicalFormulaCode] using h
    obtain ⟨p,hp⟩:=(formHeightCode_valid _).mp h'.1
    have hheight : formHeight p=(unpair n).1 := by rw [← hp,formHeightCode_code] at h'; exact h'.2
    have en : encodeFormula p=n := by unfold encodeFormula; rw [hp,hheight]; exact Aperture.Batch.encoded n
    exact ⟨p,en ▸ decodeFormula_encode p⟩
  · rintro ⟨p,hp⟩
    rw [← encodeFormula_of_decode hp]
    simp [canonicalFormulaCode,encodeFormula,formHeightCode_code,Nat.ne_of_gt (formHeight_pos _)]

#print axioms formHeightCode_valid
#print axioms canonicalFormulaCode_prim
#print axioms canonicalFormulaCode_exact
end L2Logic.CodedOmega
