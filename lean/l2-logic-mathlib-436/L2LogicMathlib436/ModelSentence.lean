import L2Logic.ArithmeticRelations
import L2LogicMathlib436.AssignmentNumeric
import L2LogicMathlib436.SyntaxChecks
import ArithmeticCodingMathlib.PrimrecBridge
import ArithmeticCoding.Numeric

/-! The actual arithmetized coded-model clauses. Roster and truth
parameters are ordinary L2 set variables; both share the numerical
coding already used in the verifier. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic L2Logic.CodedOmega L2Logic.L2
open PALogic.Spec.PA
open Aperture.Bridge Aperture.Code

private theorem unaryLiteral {f : Nat→Nat} (h : Primrec f) : ∃ p : PR 1, ∀ n, unary p n=f n := by
  have h' : Primrec (fun v : List.Vector Nat 1=>f (v.get 0)) :=
    h.comp (Primrec.vector_get.comp Primrec.id (Primrec.const (0:Fin 1)))
  obtain ⟨p,hp⟩:=Aperture.ComputabilityBridge.literalPR (Nat.Primrec'.prim_iff.mpr h')
  exact ⟨p,fun n=>hp (cons n Fin.elim0)⟩

noncomputable def unaryCode (f : Nat→Nat) (h : Primrec f) : PR 1 := Classical.choose (unaryLiteral h)
theorem unaryCode_exact (f : Nat→Nat) (h : Primrec f) (n : Nat) : unary (unaryCode f h) n=f n :=
  Classical.choose_spec (unaryLiteral h) n

noncomputable def binaryCode (f : Nat→Nat→Nat) (h : Primrec₂ f) : PR 2 :=
  Classical.choose (Aperture.ComputabilityBridge.literalPR₂ h)
theorem binaryCode_exact (f : Nat→Nat→Nat) (h : Primrec₂ f) (a b : Nat) :
    test (binaryCode f h) a b=f a b := Classical.choose_spec (Aperture.ComputabilityBridge.literalPR₂ h) a b

noncomputable def termHeightPR {n : Nat} (t : PR n) := one (unaryCode termHeightCode termHeightCode_prim) t
noncomputable def formHeightPR {n : Nat} (p : PR n) := one (unaryCode formHeightCode formHeightCode_prim) p
noncomputable def termEvalPR {n : Nat} (a t : PR n) := two (binaryCode evalTermRaw evalTermRaw_prim) a t
noncomputable def lookupPR {n : Nat} (a x : PR n) := two (binaryCode lookupRaw lookupRaw_prim) a x
noncomputable def arithPR {n : Nat} (p : PR n) :=
  one (unaryCode (fun p=>bif arithRaw () p then 1 else 0)
    (Primrec.cond (arithRaw_prim.comp (Primrec.const ()) Primrec.id) (Primrec.const 1) (Primrec.const 0))) p
private theorem setFreeBit_prim : Primrec₂ (fun X p=>bif setFree X p then 1 else 0) :=
  Primrec.cond setFree_prim (Primrec.const 1) (Primrec.const 0)
noncomputable def setFreePR {n : Nat} (X p : PR n) :=
  two (binaryCode (fun X p=>bif setFree X p then 1 else 0) setFreeBit_prim) X p

@[simp] theorem termHeightPR_eval {n : Nat} (t : PR n) (xs) :
    (termHeightPR t).eval xs=termHeightCode (t.eval xs) := by rw [termHeightPR,runOne,unaryCode_exact]
@[simp] theorem formHeightPR_eval {n : Nat} (p : PR n) (xs) :
    (formHeightPR p).eval xs=formHeightCode (p.eval xs) := by rw [formHeightPR,runOne,unaryCode_exact]
@[simp] theorem termEvalPR_eval {n : Nat} (a t : PR n) (xs) :
    (termEvalPR a t).eval xs=evalTermRaw (a.eval xs) (t.eval xs) := by rw [termEvalPR,runTwo,binaryCode_exact]
@[simp] theorem lookupPR_eval {n : Nat} (a x : PR n) (xs) :
    (lookupPR a x).eval xs=lookupRaw (a.eval xs) (x.eval xs) := by rw [lookupPR,runTwo,binaryCode_exact]
@[simp] theorem arithPR_eval {n : Nat} (p : PR n) (xs) :
    (arithPR p).eval xs=(bif arithRaw () (p.eval xs) then 1 else 0) := by rw [arithPR,runOne,unaryCode_exact]
@[simp] theorem setFreePR_eval {n : Nat} (X p : PR n) (xs) :
    (setFreePR X p).eval xs=(bif setFree (X.eval xs) (p.eval xs) then 1 else 0) := by rw [setFreePR,runTwo,binaryCode_exact]

def code2 {n : Nat} (tag : Nat) (p q : PR n) := Aperture.Code.pair (constant tag) (Aperture.Code.pair p q)
def code1 {n : Nat} (tag : Nat) (p : PR n) := Aperture.Code.pair (constant tag) p
def push {n : Nat} (x v a : PR n) := inc (Aperture.Code.pair (Aperture.Code.pair x v) a)
def relEq {n : Nat} (p q : PR n) : Relation n := .check (eqIf p q (constant 1) .zero)
def relLt {n : Nat} (p q : PR n) : Relation n := .check (ltIf p q (constant 1) .zero)
def satCode {n : Nat} (S : Nat) (p a b : PR n) : Relation n := .mem S (Aperture.Code.pair p (Aperture.Code.pair a b))
def rowCode {n : Nat} (R : Nat) (i v : PR n) : Relation n := .mem R (Aperture.Code.pair i v)
noncomputable def termValid {n : Nat} (t : PR n) : Relation n := relLt .zero (termHeightPR t)
noncomputable def formValid {n : Nat} (p : PR n) : Relation n := relLt .zero (formHeightPR p)

@[simp] theorem code2_eval {n : Nat} (tag : Nat) (p q : PR n) (xs) :
    (code2 tag p q).eval xs=L2Logic.CodedOmega.pair tag (L2Logic.CodedOmega.pair (p.eval xs) (q.eval xs)) := by
  simp [code2,runPair,runConstant]
@[simp] theorem code1_eval {n : Nat} (tag : Nat) (p : PR n) (xs) :
    (code1 tag p).eval xs=L2Logic.CodedOmega.pair tag (p.eval xs) := by simp [code1,runPair,runConstant]
@[simp] theorem push_eval {n : Nat} (x v a : PR n) (xs) :
    (push x v a).eval xs=pushRaw (x.eval xs) (v.eval xs) (a.eval xs) := by simp [push,pushRaw,runInc,runPair]

theorem relEq_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p q : PR n) (xs) :
    Relation.holds M s (relEq p q) xs ↔ p.eval xs=q.eval xs := by
  simp [relEq,Relation.holds,runEq,runConstant,PR.eval]
theorem relLt_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p q : PR n) (xs) :
    Relation.holds M s (relLt p q) xs ↔ p.eval xs<q.eval xs := by
  simp [relLt,Relation.holds,runLt,runConstant,PR.eval]
theorem satCode_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (S : Nat) (p a b : PR n) (xs) :
    Relation.holds M s (satCode S p a b) xs ↔ M (s S) (L2Logic.CodedOmega.pair (p.eval xs) (L2Logic.CodedOmega.pair (a.eval xs) (b.eval xs))) := by
  simp [satCode,Relation.holds,runPair]
theorem rowCode_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (R : Nat) (i v : PR n) (xs) :
    Relation.holds M s (rowCode R i v) xs ↔ M (s R) (L2Logic.CodedOmega.pair (i.eval xs) (v.eval xs)) := by
  simp [rowCode,Relation.holds,runPair]

def closeAll : {n : Nat}→Relation n→Relation 0
  | 0,p=>p
  | _n+1,p=>closeAll (.all p)

theorem closeAll_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p : Relation n) :
    Relation.holds M s (closeAll p) Fin.elim0 ↔ ∀ xs, Relation.holds M s p xs := by
  induction n with
  | zero =>
    constructor
    · intro h xs; have e : xs=Fin.elim0:=funext fun i=>Fin.elim0 i; exact e ▸ h
    · intro h; exact h _
  | succ n ih =>
    rw [closeAll,ih]
    constructor
    · intro h xs
      have he : cons (xs 0) (fun i=>xs i.succ)=xs := by
        funext i; refine Fin.cases rfl (fun _=>rfl) i
      exact he ▸ h (fun i=>xs i.succ) (xs 0)
    · intro h xs v; exact h (cons v xs)

noncomputable def eqClause (S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  closeAll (.imp (.and (termValid t) (termValid u))
    (.iff (satCode S (code2 0 t u) a b) (relEq (termEvalPR a t) (termEvalPR a u))))

noncomputable def ltClause (S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  closeAll (.imp (.and (termValid t) (termValid u))
    (.iff (satCode S (code2 1 t u) a b) (relLt (termEvalPR a t) (termEvalPR a u))))

noncomputable def memClause (R S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let X : PR 4 := .proj 3
  closeAll (.imp (termValid t)
    (.iff (satCode S (code2 2 t X) a b) (rowCode R (lookupPR b X) (termEvalPR a t))))

noncomputable def impClause (S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  let q : PR 4 := .proj 3
  closeAll (.imp (.and (formValid p) (formValid q))
    (.iff (satCode S (code2 3 p q) a b) (.imp (satCode S p a b) (satCode S q a b))))

noncomputable def negClause (S : Nat) : Relation 0 :=
  let a : PR 3 := .proj 0
  let b : PR 3 := .proj 1
  let p : PR 3 := .proj 2
  closeAll (.imp (formValid p)
    (.iff (satCode S (code1 4 p) a b) (.neg (satCode S p a b))))

noncomputable def all0Clause (S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let x : PR 4 := .proj 2
  let p : PR 4 := .proj 3
  closeAll (.imp (formValid p)
    (.iff (satCode S (code2 5 x p) a b) (.all
      (satCode S (.proj 4) (push (.proj 3) (.proj 0) (.proj 1)) (.proj 2)))))

noncomputable def all1Clause (S : Nat) : Relation 0 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let X : PR 4 := .proj 2
  let p : PR 4 := .proj 3
  closeAll (.imp (formValid p)
    (.iff (satCode S (code2 6 X p) a b) (.all
      (satCode S (.proj 4) (.proj 1) (push (.proj 3) (.proj 0) (.proj 2))))))

noncomputable def compositionalRel (R S : Nat) : Relation 0 :=
  .and (eqClause S) (.and (ltClause S) (.and (memClause R S) (.and (impClause S)
    (.and (negClause S) (.and (all0Clause S) (all1Clause S))))))

noncomputable def compositionalFormula (R S : Nat) : L2.Form :=
  (compositionalRel R S).compile Fin.elim0

theorem compositional_arith (R S : Nat) : IsArith (compositionalFormula R S) :=
  Relation.compile_arith _ _

#print axioms compositional_arith
end L2Logic.Arithmetized

namespace L2Logic.Arithmetized
open L2Logic L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA
open Aperture.Bridge Aperture.Code

def rawSat (S : Real) (p a b : Nat) : Prop := S (L2Logic.CodedOmega.pair p (L2Logic.CodedOmega.pair a b))

def rawEq (S : Real) : Prop :=
  ∀ a b t u, (0<termHeightCode t ∧ 0<termHeightCode u) →
    (rawSat S (L2Logic.CodedOmega.pair 0 (L2Logic.CodedOmega.pair t u)) a b ↔ evalTermRaw a t=evalTermRaw a u)

def rawLt (S : Real) : Prop :=
  ∀ a b t u, (0<termHeightCode t ∧ 0<termHeightCode u) →
    (rawSat S (L2Logic.CodedOmega.pair 1 (L2Logic.CodedOmega.pair t u)) a b ↔ evalTermRaw a t<evalTermRaw a u)

def rawMem (R S : Real) : Prop :=
  ∀ a b t X, 0<termHeightCode t →
    (rawSat S (L2Logic.CodedOmega.pair 2 (L2Logic.CodedOmega.pair t X)) a b ↔ member R (lookupRaw b X) (evalTermRaw a t))

def rawImp (S : Real) : Prop :=
  ∀ a b p q, (0<formHeightCode p ∧ 0<formHeightCode q) →
    (rawSat S (L2Logic.CodedOmega.pair 3 (L2Logic.CodedOmega.pair p q)) a b ↔ (rawSat S p a b→ rawSat S q a b))

def rawNeg (S : Real) : Prop :=
  ∀ a b p, 0<formHeightCode p →
    (rawSat S (L2Logic.CodedOmega.pair 4 p) a b ↔ ¬ rawSat S p a b)

def rawAll0 (S : Real) : Prop :=
  ∀ a b x p, 0<formHeightCode p →
    (rawSat S (L2Logic.CodedOmega.pair 5 (L2Logic.CodedOmega.pair x p)) a b ↔ ∀ v, rawSat S p (pushRaw x v a) b)

def rawAll1 (S : Real) : Prop :=
  ∀ a b X p, 0<formHeightCode p →
    (rawSat S (L2Logic.CodedOmega.pair 6 (L2Logic.CodedOmega.pair X p)) a b ↔ ∀ v, rawSat S p a (pushRaw X v b))

def RawCompositional (R S : Real) : Prop :=
  rawEq S ∧ rawLt S ∧ rawMem R S ∧ rawImp S ∧ rawNeg S ∧ rawAll0 S ∧ rawAll1 S

theorem rawSat_code (S : Real) (p : L2.Form) (a b : Assignment) :
    rawSat S (formCode p) (assignmentCode a) (assignmentCode b) ↔ Sat S a b p := Iff.rfl

theorem rawCompositional_iff (R S : Real) : RawCompositional R S ↔ Compositional R S := by
  constructor
  · rintro ⟨he,hl,hm,hi,hn,h0,h1⟩
    constructor
    · intro a b t u
      have h := he (assignmentCode a) (assignmentCode b) (termCode t) (termCode u)
        (by simp [termHeightCode_code,termHeight_pos])
      simpa [rawSat,Sat,key,formCode,evalTermRaw_code] using h
    · intro a b t u
      have h := hl (assignmentCode a) (assignmentCode b) (termCode t) (termCode u)
        (by simp [termHeightCode_code,termHeight_pos])
      simpa [rawSat,Sat,key,formCode,evalTermRaw_code] using h
    · intro a b t X
      have h := hm (assignmentCode a) (assignmentCode b) (termCode t) X
        (by simp [termHeightCode_code,termHeight_pos])
      simpa [rawSat,Sat,key,formCode,evalTermRaw_code,lookupRaw_code] using h
    · intro a b p q
      have h := hi (assignmentCode a) (assignmentCode b) (formCode p) (formCode q)
        (by simp [formHeightCode_code,formHeight_pos])
      simpa [rawSat,Sat,key,formCode] using h
    · intro a b p
      have h := hn (assignmentCode a) (assignmentCode b) (formCode p)
        (by simp [formHeightCode_code,formHeight_pos])
      simpa [rawSat,Sat,key,formCode] using h
    · intro a b x p
      have h := h0 (assignmentCode a) (assignmentCode b) x (formCode p)
        (by simp [formHeightCode_code,formHeight_pos])
      simpa [rawSat,Sat,key,formCode,pushRaw_code] using h
    · intro a b X p
      have h := h1 (assignmentCode a) (assignmentCode b) X (formCode p)
        (by simp [formHeightCode_code,formHeight_pos])
      simpa [rawSat,Sat,key,formCode,pushRaw_code] using h
  · intro h
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
    · intro a b t u hv
      obtain ⟨T,rfl⟩ := (termHeightCode_valid t).mp (Nat.ne_of_gt hv.1)
      obtain ⟨U,rfl⟩ := (termHeightCode_valid u).mp (Nat.ne_of_gt hv.2)
      have hh:=h.eq (assignmentDecode a) (assignmentDecode b) T U
      rw [←evalTermRaw_code (assignmentDecode a) T,←evalTermRaw_code (assignmentDecode a) U] at hh
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode] using hh
    · intro a b t u hv
      obtain ⟨T,rfl⟩ := (termHeightCode_valid t).mp (Nat.ne_of_gt hv.1)
      obtain ⟨U,rfl⟩ := (termHeightCode_valid u).mp (Nat.ne_of_gt hv.2)
      have hh:=h.lt (assignmentDecode a) (assignmentDecode b) T U
      rw [←evalTermRaw_code (assignmentDecode a) T,←evalTermRaw_code (assignmentDecode a) U] at hh
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode] using hh
    · intro a b t X hv
      obtain ⟨T,rfl⟩ := (termHeightCode_valid t).mp (Nat.ne_of_gt hv)
      have hh:=h.mem (assignmentDecode a) (assignmentDecode b) T X
      rw [←evalTermRaw_code (assignmentDecode a) T,←lookupRaw_code (assignmentDecode b) X] at hh
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode] using hh
    · intro a b p q hv
      obtain ⟨P,rfl⟩ := (formHeightCode_valid p).mp (Nat.ne_of_gt hv.1)
      obtain ⟨Q,rfl⟩ := (formHeightCode_valid q).mp (Nat.ne_of_gt hv.2)
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode] using h.imp (assignmentDecode a) (assignmentDecode b) P Q
    · intro a b p hv
      obtain ⟨P,rfl⟩ := (formHeightCode_valid p).mp (Nat.ne_of_gt hv)
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode] using h.neg (assignmentDecode a) (assignmentDecode b) P
    · intro a b x p hv
      obtain ⟨P,rfl⟩ := (formHeightCode_valid p).mp (Nat.ne_of_gt hv)
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode,←pushRaw_code] using h.all0 (assignmentDecode a) (assignmentDecode b) x P
    · intro a b X p hv
      obtain ⟨P,rfl⟩ := (formHeightCode_valid p).mp (Nat.ne_of_gt hv)
      simpa [rawSat,Sat,key,formCode,assignmentCode_decode,←pushRaw_code] using h.all1 (assignmentDecode a) (assignmentDecode b) X P

#print axioms rawCompositional_iff
end L2Logic.Arithmetized

namespace L2Logic.Arithmetized
open L2Logic L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized.Relation

def vec3 (a b c : Nat) : Fin 3→Nat := cons a (cons b (cons c Fin.elim0))
def vec4 (a b c d : Nat) : Fin 4→Nat := cons a (vec3 b c d)
def vec5 (a b c d e : Nat) : Fin 5→Nat := cons a (vec4 b c d e)

@[simp] theorem vec3_0 (a b c : Nat) : vec3 a b c 0=a := rfl
@[simp] theorem vec3_1 (a b c : Nat) : vec3 a b c 1=b := rfl
@[simp] theorem vec3_2 (a b c : Nat) : vec3 a b c 2=c := rfl
@[simp] theorem vec4_0 (a b c d : Nat) : vec4 a b c d 0=a := rfl
@[simp] theorem vec4_1 (a b c d : Nat) : vec4 a b c d 1=b := rfl
@[simp] theorem vec4_2 (a b c d : Nat) : vec4 a b c d 2=c := rfl
@[simp] theorem vec4_3 (a b c d : Nat) : vec4 a b c d 3=d := rfl
@[simp] theorem vec5_0 (a b c d e : Nat) : vec5 a b c d e 0=a := rfl
@[simp] theorem vec5_1 (a b c d e : Nat) : vec5 a b c d e 1=b := rfl
@[simp] theorem vec5_2 (a b c d e : Nat) : vec5 a b c d e 2=c := rfl
@[simp] theorem vec5_3 (a b c d e : Nat) : vec5 a b c d e 3=d := rfl
@[simp] theorem vec5_4 (a b c d e : Nat) : vec5 a b c d e 4=e := rfl
@[simp] theorem cons_vec4 (v a b c d : Nat) : cons v (vec4 a b c d)=vec5 v a b c d := rfl

theorem forall3 (P : (Fin 3→Nat)→Prop) : (∀ xs,P xs) ↔ ∀ a b c,P (vec3 a b c) := by
  constructor
  · intro h a b c; exact h _
  · intro h xs
    have eq : vec3 (xs 0) (xs 1) (xs 2)=xs := by
      funext i
      refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
    exact eq ▸ h _ _ _

theorem forall4 (P : (Fin 4→Nat)→Prop) : (∀ xs,P xs) ↔ ∀ a b c d,P (vec4 a b c d) := by
  constructor
  · intro h a b c d; exact h _
  · intro h xs
    have eq : vec4 (xs 0) (xs 1) (xs 2) (xs 3)=xs := by
      funext i
      refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.elim0 m) l) k) j) i
    exact eq ▸ h _ _ _ _

theorem forall5 (P : (Fin 5→Nat)→Prop) : (∀ xs,P xs) ↔ ∀ a b c d e,P (vec5 a b c d e) := by
  constructor
  · intro h a b c d e; exact h _
  · intro h xs
    have eq : vec5 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)=xs := by
      funext i
      refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.cases rfl (fun z=>Fin.elim0 z) m) l) k) j) i
    exact eq ▸ h _ _ _ _ _

theorem imp_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p q : Relation n) (xs) :
    Relation.holds M s (.imp p q) xs ↔ (Relation.holds M s p xs→Relation.holds M s q xs) := Iff.rfl
theorem neg_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p : Relation n) (xs) :
    Relation.holds M s (.neg p) xs ↔ ¬Relation.holds M s p xs := Iff.rfl
theorem all_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p : Relation (n+1)) (xs) :
    Relation.holds M s (.all p) xs ↔ ∀ v,Relation.holds M s p (cons v xs) := Iff.rfl

theorem raw_eqClause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (eqClause S) Fin.elim0 ↔ rawEq (s S) := by
  simp [eqClause,closeAll_holds,forall4,rawEq,rawSat,imp_holds,holds_and,holds_iff,
    termValid,relLt_holds,relEq_holds,satCode_holds,PR.eval]

theorem raw_ltClause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (ltClause S) Fin.elim0 ↔ rawLt (s S) := by
  simp [ltClause,closeAll_holds,forall4,rawLt,rawSat,imp_holds,holds_and,holds_iff,
    termValid,relLt_holds,satCode_holds,PR.eval]

theorem raw_memClause (s : IndexEnv Real) (R S : Nat) :
    Relation.holds (fun r : Real=>r) s (memClause R S) Fin.elim0 ↔ rawMem (s R) (s S) := by
  simp [memClause,closeAll_holds,forall4,rawMem,rawSat,member,imp_holds,holds_iff,
    termValid,relLt_holds,rowCode_holds,satCode_holds,PR.eval]

theorem raw_impClause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (impClause S) Fin.elim0 ↔ rawImp (s S) := by
  simp [impClause,closeAll_holds,forall4,rawImp,rawSat,imp_holds,holds_and,holds_iff,
    formValid,relLt_holds,satCode_holds,PR.eval]

theorem raw_negClause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (negClause S) Fin.elim0 ↔ rawNeg (s S) := by
  simp [negClause,closeAll_holds,forall3,rawNeg,rawSat,imp_holds,holds_iff,neg_holds,
    formValid,relLt_holds,satCode_holds,PR.eval]

theorem raw_all0Clause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (all0Clause S) Fin.elim0 ↔ rawAll0 (s S) := by
  simp [all0Clause,closeAll_holds,forall4,rawAll0,rawSat,imp_holds,holds_iff,all_holds,
    formValid,relLt_holds,satCode_holds,PR.eval]

theorem raw_all1Clause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (all1Clause S) Fin.elim0 ↔ rawAll1 (s S) := by
  simp [all1Clause,closeAll_holds,forall4,rawAll1,rawSat,imp_holds,holds_iff,all_holds,
    formValid,relLt_holds,satCode_holds,PR.eval]

theorem compositionalFormula_exact (R S : Nat) (a : Env) (s : IndexEnv Real) :
    (compositionalFormula R S).holdsIndexed (fun r : Real=>r) a s ↔ Compositional (s R) (s S) := by
  rw [compositionalFormula,Relation.compile_holds]
  have h : (fun i : Fin 0=>Term.eval a (Fin.elim0 i))=Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [h,compositionalRel]
  simp only [holds_and,raw_eqClause,raw_ltClause,raw_memClause,raw_impClause,raw_negClause,
    raw_all0Clause,raw_all1Clause]
  exact rawCompositional_iff _ _

#print axioms compositionalFormula_exact
end L2Logic.Arithmetized

namespace L2Logic.Arithmetized
open L2Logic L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized.Relation

def andCode {n : Nat} (p q : PR n) := code1 4 (code2 3 p (code1 4 q))
def iffCode {n : Nat} (p q : PR n) := andCode (code2 3 p q) (code2 3 q p)
def ex1Code {n : Nat} (X p : PR n) := code1 4 (code2 6 X (code1 4 p))
def arithCACode {n : Nat} (x X p : PR n) :=
  ex1Code X (code2 5 x (iffCode (code2 2 (code1 0 x) X) p))

def arithCANat (x X p : Nat) :=
  (arithCACode (PR.proj (0:Fin 3)) (.proj 1) (.proj 2)).eval (vec3 x X p)

theorem arithCANat_code (x X : Nat) (p : L2.Form) :
    arithCANat x X (formCode p)=formCode (arithCA x X p) := by
  simp [arithCANat,arithCACode,ex1Code,iffCode,andCode,arithCA,L2.Form.ex1,L2.Form.iff,
    L2.Form.and,formCode,termCode,PR.eval]

theorem arithCACode_eval {n : Nat} (x X p : PR n) (xs) :
    (arithCACode x X p).eval xs=arithCANat (x.eval xs) (X.eval xs) (p.eval xs) := by
  simp [arithCANat,arithCACode,ex1Code,iffCode,andCode,PR.eval]

noncomputable def comprehensionClause (S : Nat) : Relation 0 :=
  let a : PR 5 := .proj 0
  let b : PR 5 := .proj 1
  let x : PR 5 := .proj 2
  let X : PR 5 := .proj 3
  let p : PR 5 := .proj 4
  closeAll (.imp (.and (formValid p) (.and (relEq (arithPR p) (constant 1)) (relEq (setFreePR X p) .zero)))
    (satCode S (arithCACode x X p) a b))

def RawComprehension (S : Real) : Prop :=
  ∀ a b x X p, (0<formHeightCode p ∧ arithRaw () p=true ∧ setFree X p=false) →
    rawSat S (arithCANat x X p) a b

theorem rawComprehension_iff (S : Real) : RawComprehension S ↔ ModelArithmeticComprehension S := by
  have fresh (X : Nat) (p : L2.Form) : setFree X (formCode p)=false ↔ X∉p.freeSetVars := by
    rw [← Bool.not_eq_true,setFree_code]
  constructor
  · intro h p hp a b x X hf
    have v := h (assignmentCode a) (assignmentCode b) x X (formCode p)
      ⟨by simp [formHeightCode_code,formHeight_pos],by simpa [arithRaw_code,L2Logic.ACA0.arithCheck_exact] using hp,(fresh X p).mpr hf⟩
    simpa [arithCANat_code,rawSat,Sat,key] using v
  · intro h a b x X p hp
    obtain ⟨P,rfl⟩ := (formHeightCode_valid p).mp (Nat.ne_of_gt hp.1)
    have v := h P (L2Logic.ACA0.arithCheck_exact P |>.mp (by simpa only [arithRaw_code] using hp.2.1))
      (assignmentDecode a) (assignmentDecode b) x X ((fresh X P).mp hp.2.2)
    simpa [arithCANat_code,rawSat,Sat,key,assignmentCode_decode] using v

theorem raw_comprehensionClause (s : IndexEnv Real) (S : Nat) :
    Relation.holds (fun r : Real=>r) s (comprehensionClause S) Fin.elim0 ↔ RawComprehension (s S) := by
  simp [comprehensionClause,closeAll_holds,forall5,RawComprehension,rawSat,imp_holds,holds_and,
    relEq_holds,relLt_holds,satCode_holds,formValid,arithCACode_eval,PR.eval,runConstant]

noncomputable def modelBody (R S : Nat) : L2.Form :=
  (.and (compositionalRel R S) (comprehensionClause S) : Relation 0).compile Fin.elim0

noncomputable def omegaUnclosed : L2.Form := .ex1 0 (.ex1 1 (modelBody 0 1))

theorem modelBody_exact (R S : Nat) (a : Env) (s : IndexEnv Real) :
    (modelBody R S).holdsIndexed (fun r : Real=>r) a s ↔
      Compositional (s R) (s S) ∧ ModelArithmeticComprehension (s S) := by
  rw [modelBody,Relation.compile_holds]
  have h : (fun i : Fin 0=>Term.eval a (Fin.elim0 i))=Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [h,holds_and,raw_comprehensionClause,rawComprehension_iff]
  have ec := compositionalFormula_exact R S a s
  rw [compositionalFormula,Relation.compile_holds,h] at ec
  rw [ec]

theorem omegaUnclosed_exact (a : Env) (s : IndexEnv Real) :
    omegaUnclosed.holdsIndexed (fun r : Real=>r) a s ↔
      ∃ R S : Real, Compositional R S ∧ ModelArithmeticComprehension S := by
  unfold omegaUnclosed
  rw [Indexed.l2_ex1_holds]
  apply exists_congr fun R=>?_
  rw [Indexed.l2_ex1_holds]
  apply exists_congr fun S=>?_
  rw [modelBody_exact]
  simp [IndexEnv.update]

/-- Closing all free numerical variables is harmless for the model
sentence because its semantic characterization is independent of the
ambient number assignment. This is literal ordinary universal syntax. -/
def closeNumbers (p : L2.Form) : L2.Form :=
  p.freeNumVars.foldr L2.Form.all0 p

theorem closeNumbers_free (p : L2.Form) : (closeNumbers p).freeNumVars=[] := by
  have h (xs : List Nat) : ∀ x, x∈(xs.foldr L2.Form.all0 p).freeNumVars ↔ x∈p.freeNumVars ∧ x∉xs := by
    induction xs with
    | nil=>simp
    | cons y ys ih=>
      intro x
      simp [L2.Form.freeNumVars,ih,and_assoc,and_comm]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact ((h p.freeNumVars x).mp hx).2 ((h p.freeNumVars x).mp hx).1

theorem closeNumbers_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (p : L2.Form) (P : Prop) (h : ∀ a,p.holdsIndexed M a s ↔ P) :
    ∀ a,(closeNumbers p).holdsIndexed M a s ↔ P := by
  unfold closeNumbers
  generalize p.freeNumVars=xs
  induction xs with
  | nil=>exact h
  | cons x xs ih=>
    intro a
    change (∀ n,(xs.foldr L2.Form.all0 p).holdsIndexed M (a.update x n) s)↔P
    constructor
    · intro e; exact (ih _).mp (e 0)
    · intro e n; exact (ih _).mpr e

noncomputable def omegaSentence : L2.Form := closeNumbers omegaUnclosed
theorem omegaSentence_numClosed : omegaSentence.freeNumVars=[] := closeNumbers_free _
theorem omegaSentence_exact (a : Env) (s : IndexEnv Real) :
    omegaSentence.holdsIndexed (fun r : Real=>r) a s ↔
      ∃ R S : Real, Compositional R S ∧ ModelArithmeticComprehension S :=
  closeNumbers_holds _ _ _ _ (fun a=>omegaUnclosed_exact a s) a

#print axioms arithCANat_code
#print axioms modelBody_exact
#print axioms omegaSentence_exact
end L2Logic.Arithmetized
