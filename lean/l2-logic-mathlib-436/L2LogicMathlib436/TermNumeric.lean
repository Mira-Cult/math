import L2LogicMathlib436.NumericSyntax
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA

def liftHeight (a : Nat) : Nat := if a=0 then 0 else a+1
def joinHeight (a b : Nat) : Nat := if a=0 ∨ b=0 then 0 else max a b+1

theorem liftHeight_prim : Primrec liftHeight :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) Primrec.succ

theorem joinHeight_prim : Primrec₂ joinHeight :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).or
    (Primrec.eq.comp Primrec.snd (Primrec.const 0))) (Primrec.const 0)
    (Primrec.succ.comp Primrec.nat_max)

def termStep (_u : Unit) (n : Nat) (l : List Nat) : Nat :=
  let a := (unpair n).1
  let b := (unpair n).2
  let pr := previous 0 n l
  if a=0 then 1
  else if a=1 then if b=0 then 1 else 0
  else if a=2 then liftHeight (pr b)
  else if a=3 ∨ a=4 then joinHeight (pr (unpair b).1) (pr (unpair b).2)
  else 0

theorem termStep_prim : Primrec (fun p : Unit × Nat × List Nat => termStep p.1 p.2.1 p.2.2) := by
  let N : Primrec (fun p : Unit × Nat × List Nat=>p.2.1) := Primrec.fst.comp Primrec.snd
  let L : Primrec (fun p : Unit × Nat × List Nat=>p.2.2) := Primrec.snd.comp Primrec.snd
  let A : Primrec (fun p : Unit × Nat × List Nat=>(unpair p.2.1).1) := Primrec.fst.comp (unpair_prim.comp N)
  let B : Primrec (fun p : Unit × Nat × List Nat=>(unpair p.2.1).2) := Primrec.snd.comp (unpair_prim.comp N)
  have back (f : Unit × Nat × List Nat→Nat) (hf : Primrec f) :
    Primrec (fun p=>previous 0 p.2.1 p.2.2 (f p)) :=
    (previous_prim 0).comp (N.pair (L.pair hf))
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 0)) (Primrec.const 1)
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 1))
  · exact Primrec.ite (Primrec.eq.comp B (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  apply Primrec.ite (Primrec.eq.comp A (Primrec.const 2))
  · exact liftHeight_prim.comp (back _ B)
  apply Primrec.ite ((Primrec.eq.comp A (Primrec.const 3)).or (Primrec.eq.comp A (Primrec.const 4))) _ (Primrec.const 0)
  exact joinHeight_prim.comp (back _ (Primrec.fst.comp (unpair_prim.comp B))) (back _ (Primrec.snd.comp (unpair_prim.comp B)))

def termHeightCode (n : Nat) := courseValue termStep () n

theorem termHeightCode_prim : Primrec termHeightCode :=
  (courseValue_prim termStep termStep_prim).comp (Primrec.const ()) Primrec.id

theorem termHeightCode_code (t : Term) : termHeightCode (termCode t)=termHeight t := by
  induction t with
  | var x => simp [termHeightCode,courseValue,termCode,termStep,termHeight]
  | zero => simp [termHeightCode,courseValue,termCode,termStep,termHeight]
  | succ t ih =>
    change termStep () (pair 2 (termCode t)) (courseTable termStep () (pair 2 (termCode t)))=_
    simp only [termStep,unpair_pair,Nat.reduceEqDiff,↓reduceIte]
    rw [previous_correct _ _ _ _ _ (pair_left_lt 2 _ (by decide))]
    change liftHeight (termHeightCode (termCode t))=_
    rw [ih]; simp [liftHeight,termHeight]
    have pos : termHeight t>0 := by cases t <;> simp [termHeight]
    simp [Nat.ne_of_gt pos]
  | add t u ih jh =>
    change termStep () (pair 3 (pair (termCode t) (termCode u))) (courseTable termStep () (pair 3 (pair (termCode t) (termCode u))))=_
    simp only [termStep,unpair_pair,Nat.reduceEqDiff,↓reduceIte,true_or]
    have h := pair_left_lt 3 (pair (termCode t) (termCode u)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change joinHeight (termHeightCode (termCode t)) (termHeightCode (termCode u))=_
    rw [ih,jh]
    have ht : termHeight t>0 := by cases t <;> simp [termHeight]
    have hu : termHeight u>0 := by cases u <;> simp [termHeight]
    simp [joinHeight,termHeight,Nat.ne_of_gt ht,Nat.ne_of_gt hu]
  | mul t u ih jh =>
    change termStep () (pair 4 (pair (termCode t) (termCode u))) (courseTable termStep () (pair 4 (pair (termCode t) (termCode u))))=_
    simp only [termStep,unpair_pair,Nat.reduceEqDiff,↓reduceIte,false_or]
    have h := pair_left_lt 4 (pair (termCode t) (termCode u)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change joinHeight (termHeightCode (termCode t)) (termHeightCode (termCode u))=_
    rw [ih,jh]
    have ht : termHeight t>0 := by cases t <;> simp [termHeight]
    have hu : termHeight u>0 := by cases u <;> simp [termHeight]
    simp [joinHeight,termHeight,Nat.ne_of_gt ht,Nat.ne_of_gt hu]

#print axioms termHeightCode_prim
#print axioms termHeightCode_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA

theorem termHeight_pos (t : Term) : 0 < termHeight t := by cases t <;> simp [termHeight]

theorem termHeightCode_valid (n : Nat) : termHeightCode n≠0 ↔ ∃ t : Term, termCode t=n := by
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
        -- Refine by explicit numerical tag.
        have spec : termHeightCode n =
            if a=0 then 1 else if a=1 then if b=0 then 1 else 0
            else if a=2 then liftHeight (previous 0 n (courseTable termStep () n) b)
            else if a=3 ∨ a=4 then joinHeight
              (previous 0 n (courseTable termStep () n) (unpair b).1)
              (previous 0 n (courseTable termStep () n) (unpair b).2) else 0 := by
          unfold termHeightCode courseValue termStep
          simp only [← en,unpair_pair]
        rw [spec] at good
        by_cases h0 : a=0
        · subst a; exact ⟨.var b,en⟩
        by_cases h1 : a=1
        · subst a
          have h : b=0 := by
            by_contra hf
            simp [hf,h0] at good
          subst b; exact ⟨.zero,en⟩
        by_cases h2 : a=2
        · subst a
          have hb : b<n := en ▸ pair_left_lt 2 b (by decide)
          have ht : termHeightCode b≠0 := by
            rw [previous_correct _ _ _ _ _ hb] at good
            change (if 2=0 then 1 else if 2=1 then _ else if 2=2 then liftHeight (termHeightCode b) else _)≠0 at good
            intro bad
            simp [bad,liftHeight] at good
          obtain ⟨t,et⟩:=ih b hb ht
          exact ⟨.succ t,by simp [termCode,et,en]⟩
        by_cases h34 : a=3 ∨ a=4
        · have hb : b<n := en ▸ pair_left_lt a b (by omega)
          have henc : pair (unpair b).1 (unpair b).2=b := Aperture.Batch.encoded b
          have hl : (unpair b).1<n := by have h:= (pair_bounds (unpair b).1 (unpair b).2).1; rw [show pair _ _=b from henc] at h; omega
          have hr : (unpair b).2<n := by have h:= (pair_bounds (unpair b).1 (unpair b).2).2; rw [show pair _ _=b from henc] at h; omega
          rw [previous_correct _ _ _ _ _ hl,previous_correct _ _ _ _ _ hr] at good
          have j : joinHeight (termHeightCode (unpair b).1) (termHeightCode (unpair b).2)≠0 := by simpa only [termHeightCode,h0,h1,h2,h34,↓reduceIte] using good
          have l : termHeightCode (unpair b).1≠0 := by intro z; simp [joinHeight,z] at j
          have r : termHeightCode (unpair b).2≠0 := by intro z; simp [joinHeight,z] at j
          obtain ⟨t,et⟩:=ih _ hl l
          obtain ⟨u,eu⟩:=ih _ hr r
          rcases h34 with rfl|rfl
          · exact ⟨.add t u,by simp only [termCode,et,eu]; rw [henc,en]⟩
          · exact ⟨.mul t u,by simp only [termCode,et,eu]; rw [henc,en]⟩
        · simp [h0,h1,h2,h34] at good
  · rintro ⟨t,rfl⟩
    rw [termHeightCode_code]
    exact Nat.ne_of_gt (termHeight_pos _)

#print axioms termHeightCode_valid
end L2Logic.CodedOmega
