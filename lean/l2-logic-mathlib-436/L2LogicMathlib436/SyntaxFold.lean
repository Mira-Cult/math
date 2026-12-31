import L2LogicMathlib436.FormNumeric
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA
variable {A B : Type} [Primcodable A] [Primcodable B]

/-- Each syntax fold may inspect the original child code as well as the
recursive result. This handles binding-sensitive operations and syntax
rebuilding without another course-recursion proof per operation. -/
structure TermFold (A B : Type) where
  bad : B
  var : A → Nat → B
  zero : A → B
  succ : A → Nat → B → B
  add : A → Nat → Nat → B → B → B
  mul : A → Nat → Nat → B → B → B

structure TermFold.PR (F : TermFold A B) : Prop where
  var : Primrec₂ F.var
  zero : Primrec F.zero
  succ : Primrec (fun p : A × Nat × B => F.succ p.1 p.2.1 p.2.2)
  add : Primrec (fun p : A × Nat × Nat × B × B => F.add p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  mul : Primrec (fun p : A × Nat × Nat × B × B => F.mul p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

def TermFold.step (F : TermFold A B) (a : A) (n : Nat) (l : List B) : B :=
  let tag := (unpair n).1
  let b := (unpair n).2
  let c := (unpair b).1
  let d := (unpair b).2
  let pr := previous F.bad n l
  if tag=0 then F.var a b
  else if tag=1 then if b=0 then F.zero a else F.bad
  else if tag=2 then F.succ a b (pr b)
  else if tag=3 then F.add a c d (pr c) (pr d)
  else if tag=4 then F.mul a c d (pr c) (pr d)
  else F.bad

theorem TermFold.step_prim (F : TermFold A B) (h : F.PR) :
    Primrec (fun p : A × Nat × List B=>F.step p.1 p.2.1 p.2.2) := by
  let E : Primrec (fun p : A × Nat × List B=>p.1) := Primrec.fst
  let N : Primrec (fun p : A × Nat × List B=>p.2.1) := Primrec.fst.comp Primrec.snd
  let L : Primrec (fun p : A × Nat × List B=>p.2.2) := Primrec.snd.comp Primrec.snd
  let T := Primrec.fst.comp (unpair_prim.comp N)
  let Q := Primrec.snd.comp (unpair_prim.comp N)
  let C := Primrec.fst.comp (unpair_prim.comp Q)
  let D := Primrec.snd.comp (unpair_prim.comp Q)
  have back (f : A × Nat × List B→Nat) (hf : Primrec f) :
    Primrec (fun p=>previous F.bad p.2.1 p.2.2 (f p)) :=
    (previous_prim F.bad).comp (N.pair (L.pair hf))
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 0)) (h.var.comp E Q)
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 1))
  · exact Primrec.ite (Primrec.eq.comp Q (Primrec.const 0)) (h.zero.comp E) (Primrec.const _)
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 2))
  · exact h.succ.comp (E.pair (Q.pair (back _ Q)))
  let args := E.pair (C.pair (D.pair ((back _ C).pair (back _ D))))
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 3)) (h.add.comp args)
  exact Primrec.ite (Primrec.eq.comp T (Primrec.const 4)) (h.mul.comp args) (Primrec.const _)

def TermFold.raw (F : TermFold A B) (a : A) (n : Nat) : B := courseValue F.step a n
theorem TermFold.raw_prim (F : TermFold A B) (h : F.PR) : Primrec₂ F.raw :=
  courseValue_prim F.step (F.step_prim h)

def TermFold.run (F : TermFold A B) (a : A) : Term→B
  | .var x=>F.var a x
  | .zero=>F.zero a
  | .succ t=>F.succ a (termCode t) (run F a t)
  | .add t u=>F.add a (termCode t) (termCode u) (run F a t) (run F a u)
  | .mul t u=>F.mul a (termCode t) (termCode u) (run F a t) (run F a u)

omit [Primcodable A] [Primcodable B] in theorem TermFold.raw_code (F : TermFold A B) (a : A) (t : Term) :
    F.raw a (termCode t)=F.run a t := by
  induction t with
  | var x => simp [TermFold.raw,courseValue,TermFold.step,termCode,TermFold.run]
  | zero => simp [TermFold.raw,courseValue,TermFold.step,termCode,TermFold.run]
  | succ t ih =>
    change F.step a (pair 2 (termCode t)) (courseTable F.step a (pair 2 (termCode t)))=_
    simp only [TermFold.step,unpair_pair,Nat.reduceEqDiff,↓reduceIte]
    rw [previous_correct _ _ _ _ _ (pair_left_lt 2 _ (by decide))]
    change F.succ a (termCode t) (F.raw a (termCode t))=_
    rw [ih]
    rfl
  | add t u ih jh =>
    change F.step a (pair 3 (pair (termCode t) (termCode u))) (courseTable F.step a (pair 3 (pair (termCode t) (termCode u))))=_
    simp only [TermFold.step,unpair_pair,Nat.reduceEqDiff,↓reduceIte]
    have h := pair_left_lt 3 (pair (termCode t) (termCode u)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change F.add a (termCode t) (termCode u) (F.raw a (termCode t)) (F.raw a (termCode u))=_
    rw [ih,jh]
    rfl
  | mul t u ih jh =>
    change F.step a (pair 4 (pair (termCode t) (termCode u))) (courseTable F.step a (pair 4 (pair (termCode t) (termCode u))))=_
    simp only [TermFold.step,unpair_pair,Nat.reduceEqDiff,↓reduceIte]
    have h := pair_left_lt 4 (pair (termCode t) (termCode u)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change F.mul a (termCode t) (termCode u) (F.raw a (termCode t)) (F.raw a (termCode u))=_
    rw [ih,jh]
    rfl

#print axioms TermFold.raw_prim
#print axioms TermFold.raw_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA
variable {A B : Type} [Primcodable A] [Primcodable B]

structure FormFold (A B : Type) where
  bad : B
  atom : A → Nat → Nat → Nat → B
  imp : A → Nat → Nat → B → B → B
  unary : A → Nat → Nat → Nat → B → B

structure FormFold.PR (F : FormFold A B) : Prop where
  atom : Primrec (fun p : A × Nat × Nat × Nat => F.atom p.1 p.2.1 p.2.2.1 p.2.2.2)
  imp : Primrec (fun p : A × Nat × Nat × B × B => F.imp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  unary : Primrec (fun p : A × Nat × Nat × Nat × B => F.unary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

def FormFold.step (F : FormFold A B) (a : A) (n : Nat) (l : List B) : B :=
  let tag := (unpair n).1
  let b := (unpair n).2
  let c := (unpair b).1
  let d := (unpair b).2
  let pr := previous F.bad n l
  if tag≤2 then F.atom a tag c d
  else if tag=3 then F.imp a c d (pr c) (pr d)
  else if tag=4 then F.unary a tag 0 b (pr b)
  else if tag≤6 then F.unary a tag c d (pr d)
  else F.bad

theorem FormFold.step_prim (F : FormFold A B) (h : F.PR) :
    Primrec (fun p : A × Nat × List B=>F.step p.1 p.2.1 p.2.2) := by
  let E : Primrec (fun p : A × Nat × List B=>p.1) := Primrec.fst
  let N : Primrec (fun p : A × Nat × List B=>p.2.1) := Primrec.fst.comp Primrec.snd
  let L : Primrec (fun p : A × Nat × List B=>p.2.2) := Primrec.snd.comp Primrec.snd
  let T := Primrec.fst.comp (unpair_prim.comp N)
  let Q := Primrec.snd.comp (unpair_prim.comp N)
  let C := Primrec.fst.comp (unpair_prim.comp Q)
  let D := Primrec.snd.comp (unpair_prim.comp Q)
  have back (f : A × Nat × List B→Nat) (hf : Primrec f) :
    Primrec (fun p=>previous F.bad p.2.1 p.2.2 (f p)) :=
    (previous_prim F.bad).comp (N.pair (L.pair hf))
  apply Primrec.ite (Primrec.nat_le.comp T (Primrec.const 2)) (h.atom.comp (E.pair (T.pair (C.pair D))))
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 3)) (h.imp.comp (E.pair (C.pair (D.pair ((back _ C).pair (back _ D))))))
  apply Primrec.ite (Primrec.eq.comp T (Primrec.const 4)) (h.unary.comp (E.pair (T.pair ((Primrec.const 0).pair (Q.pair (back _ Q))))))
  exact Primrec.ite (Primrec.nat_le.comp T (Primrec.const 6)) (h.unary.comp (E.pair (T.pair (C.pair (D.pair (back _ D)))))) (Primrec.const _)

def FormFold.raw (F : FormFold A B) (a : A) (n : Nat) : B := courseValue F.step a n
theorem FormFold.raw_prim (F : FormFold A B) (h : F.PR) : Primrec₂ F.raw :=
  courseValue_prim F.step (F.step_prim h)

def FormFold.run (F : FormFold A B) (a : A) : L2.Form→B
  | .eq t u=>F.atom a 0 (termCode t) (termCode u)
  | .lt t u=>F.atom a 1 (termCode t) (termCode u)
  | .mem t X=>F.atom a 2 (termCode t) X
  | .imp p q=>F.imp a (formCode p) (formCode q) (run F a p) (run F a q)
  | .neg p=>F.unary a 4 0 (formCode p) (run F a p)
  | .all0 x p=>F.unary a 5 x (formCode p) (run F a p)
  | .all1 X p=>F.unary a 6 X (formCode p) (run F a p)

omit [Primcodable A] [Primcodable B] in theorem FormFold.raw_code (F : FormFold A B) (a : A) (p : L2.Form) :
    F.raw a (formCode p)=F.run a p := by
  induction p with
  | eq t u => simp [FormFold.raw,courseValue,FormFold.step,formCode,FormFold.run]
  | lt t u => simp [FormFold.raw,courseValue,FormFold.step,formCode,FormFold.run]
  | mem t X => simp [FormFold.raw,courseValue,FormFold.step,formCode,FormFold.run]
  | imp p q ih jh =>
    change F.step a (pair 3 (pair (formCode p) (formCode q))) (courseTable F.step a (pair 3 (pair (formCode p) (formCode q))))=_
    simp only [FormFold.step,unpair_pair,Nat.reduceLeDiff,↓reduceIte]
    have h := pair_left_lt 3 (pair (formCode p) (formCode q)) (by decide)
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).1.trans_lt h),previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt h)]
    change F.imp a (formCode p) (formCode q) (F.raw a (formCode p)) (F.raw a (formCode q))=_
    rw [ih,jh]
    rfl
  | neg p ih =>
    change F.step a (pair 4 (formCode p)) (courseTable F.step a (pair 4 (formCode p)))=_
    simp only [FormFold.step,unpair_pair,Nat.reduceLeDiff,Nat.reduceEqDiff,↓reduceIte]
    rw [previous_correct _ _ _ _ _ (pair_left_lt 4 _ (by decide))]
    change F.unary a 4 0 (formCode p) (F.raw a (formCode p))=_
    rw [ih]
    rfl
  | all0 x p ih =>
    change F.step a (pair 5 (pair x (formCode p))) (courseTable F.step a (pair 5 (pair x (formCode p))))=_
    simp only [FormFold.step,unpair_pair,Nat.reduceLeDiff,Nat.reduceEqDiff,↓reduceIte]
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt (pair_left_lt 5 _ (by decide)))]
    change F.unary a 5 x (formCode p) (F.raw a (formCode p))=_
    rw [ih]
    rfl
  | all1 X p ih =>
    change F.step a (pair 6 (pair X (formCode p))) (courseTable F.step a (pair 6 (pair X (formCode p))))=_
    simp only [FormFold.step,unpair_pair,Nat.reduceLeDiff,Nat.reduceEqDiff,↓reduceIte]
    rw [previous_correct _ _ _ _ _ ((pair_bounds _ _).2.trans_lt (pair_left_lt 6 _ (by decide)))]
    change F.unary a 6 X (formCode p) (F.raw a (formCode p))=_
    rw [ih]
    rfl

#print axioms FormFold.raw_prim
#print axioms FormFold.raw_code
end L2Logic.CodedOmega
