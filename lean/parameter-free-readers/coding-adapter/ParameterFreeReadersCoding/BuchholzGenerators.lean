import ParameterFreeReadersCoding.BuchholzCode




namespace ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

theorem code_G_lt (i : Nat) (t : Term) {u : Term} (h : u∈G i t) :
    code u<code t := by
  induction t with
  | zero => simp [G] at h
  | cons j a t ia it =>
    simp only [G,List.mem_append] at h
    rcases h with h|h
    · by_cases hj : j<i
      · simp [hj] at h
      · simp [hj] at h
        rcases h with h|h
        · subst u; exact code_arg_lt j a t
        · exact Nat.lt_trans (ia h) (code_arg_lt j a t)
    · exact Nat.lt_trans (it h) (code_tail_lt j a t)

def four {n : Nat} (f : PR 4) (a b c d : PR n) : PR n :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))))

def eval4 (f : PR 4) (a b c d : Nat) : Nat :=
  f.eval (cons a (cons b (cons c (cons d Fin.elim0))))

theorem runFour {n} (f : PR 4) (a b c d : PR n) (xs : Fin n → Nat) :
    (four f a b c d).eval xs = eval4 f (a.eval xs) (b.eval xs) (c.eval xs) (d.eval xs) := by
  unfold four eval4
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j) i <;> rfl

def table2Body (f : PR 4) : PR 4 :=
  inc (pair (four f (.proj 1) (.proj 0) (.proj 2) (.proj 3)) (.proj 0))

def table2PR (f : PR 4) : PR 3 := .recN .zero (table2Body f)

def table2 (f : PR 4) (a b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => eval4 f n (pack (table2 f a b n)) a b :: table2 f a b n

def eval3 (f : PR 3) (a b c : Nat) : Nat :=
  f.eval (cons a (cons b (cons c Fin.elim0)))

def three {n : Nat} (f : PR 3) (a b c : PR n) : PR n :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

theorem runThree {n} (f : PR 3) (a b c : PR n) (xs : Fin n → Nat) :
    (three f a b c).eval xs=eval3 f (a.eval xs) (b.eval xs) (c.eval xs) := by
  unfold three eval3
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
     (fun z => Fin.elim0 z) j) j) i <;> rfl

theorem table2Eval (f : PR 4) (a b n : Nat) :
    eval3 (table2PR f) n a b=pack (table2 f a b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (table2Body f).eval
      (cons (eval3 (table2PR f) n a b) (cons n (cons a (cons b Fin.elim0))))=_
    simp only [table2Body,runInc,runPair,runFour]
    change encode (eval4 f n (eval3 (table2PR f) n a b) a b)
      (eval3 (table2PR f) n a b)+1=_
    rw [ih,table2,pack]

theorem table2LookupExact (f : PR 4) (a b i q : Nat) (h : q<i) :
    ((table2 f a b i)[i-1-q]?).getD 0=eval4 f q (pack (table2 f a b q)) a b := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [table2]
    by_cases he : q=i
    · subst q; simp
    · have hlt : q<i := by omega
      rw [show i+1-1-q=(i-1-q)+1 by omega]
      exact ih hlt

/-- G_i generator membership by a parameterized course-of-values
table. Parameters are the threshold i and candidate generator code. -/
def generatorBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (ltIf j i .zero (eqIf a u yes (tableLookup n a w))) yes)

theorem generatorBodyEval (n w i u : Nat) :
    eval4 generatorBody n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if j<i then 0 else if a=u then 1 else ((unpack w)[n-1-a]?).getD 0
      else 1 := by
  unfold eval4 generatorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,runLt,runEq,runInc,lookupEval]
  rfl

theorem generatorTableExact (i u n : Nat) :
    eval4 generatorBody n (pack (table2 generatorBody i u n)) i u =
      if uncode u∈G i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, code a<n →
        ((table2 generatorBody i u n)[n-1-code a]?).getD 0 =
          if uncode u∈G i a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [generatorBodyEval,unpack_pack,hn]
    cases t with
    | zero => simp [code,G]
    | cons j a t =>
      have ha := code_arg_lt j a t
      have ht' := code_tail_lt j a t
      rw [← hn] at ha ht'
      have hA := hr a ha
      have hT := hr t ht'
      rw [hn] at hA hT
      simp only [code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
      rw [hA,hT]
      by_cases htail : uncode u∈G i t
      · simp [htail,G]
      · by_cases hj : j<i
        · simp [htail,hj,G]
        · by_cases he : code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,G,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            cases h : decide (uncode u∈G i a) <;> simp [htail,hj,he,G,e]

def generatorPR : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four generatorBody n (three (table2PR generatorBody) n i u) i u

theorem generatorPRExact (i u n : Nat) :
    eval3 generatorPR n i u=if uncode u∈G i (uncode n) then 1 else 0 := by
  unfold eval3 generatorPR
  simp only [runFour,runThree]
  change eval4 generatorBody n (eval3 (table2PR generatorBody) n i u) i u=_
  rw [table2Eval,generatorTableExact]

#print axioms generatorPRExact

end ParameterFreeReaders.Buchholz




namespace ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

/-- First-occurrence generator scan, matching the distinct F_i
constructor rather than the all-descendants G_i constructor. -/
def firstGeneratorBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (eqIf j i (eqIf a u yes .zero)
      (ltIf i j (tableLookup n a w) .zero)) yes)

theorem firstGeneratorBodyEval (n w i u : Nat) :
    eval4 firstGeneratorBody n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if j=i then (if a=u then 1 else 0)
        else if i<j then ((unpack w)[n-1-a]?).getD 0 else 0
      else 1 := by
  unfold eval4 firstGeneratorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,runLt,runEq,runInc,lookupEval]
  rfl

theorem firstGeneratorTableExact (i u n : Nat) :
    eval4 firstGeneratorBody n (pack (table2 firstGeneratorBody i u n)) i u =
      if uncode u∈F i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, code a<n →
        ((table2 firstGeneratorBody i u n)[n-1-code a]?).getD 0 =
          if uncode u∈F i a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [firstGeneratorBodyEval,unpack_pack,hn]
    cases t with
    | zero => simp [code,F]
    | cons j a t =>
      have ha := code_arg_lt j a t
      have ht' := code_tail_lt j a t
      rw [← hn] at ha ht'
      have hA := hr a ha
      have hT := hr t ht'
      rw [hn] at hA hT
      simp only [code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
      rw [hA,hT]
      by_cases htail : uncode u∈F i t
      · simp [htail,F]
      · by_cases hj : j=i
        · by_cases he : code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,F,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            simp [htail,hj,he,F,e]
        · by_cases hj' : i<j
          · simp [htail,hj,hj',F]
          · simp [htail,hj,hj',F]

def firstGeneratorPR : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four firstGeneratorBody n (three (table2PR firstGeneratorBody) n i u) i u

theorem firstGeneratorPRExact (i u n : Nat) :
    eval3 firstGeneratorPR n i u=if uncode u∈F i (uncode n) then 1 else 0 := by
  unfold eval3 firstGeneratorPR
  simp only [runFour,runThree]
  change eval4 firstGeneratorBody n (eval3 (table2PR firstGeneratorBody) n i u) i u=_
  rw [table2Eval,firstGeneratorTableExact]

#print axioms firstGeneratorPRExact

end ParameterFreeReaders.Buchholz
