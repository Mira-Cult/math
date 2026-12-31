
import ParameterFreeReaders.BuchholzCuts
import ArithmeticCoding.Numeric

namespace ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

def code : Term → Nat
  | .zero => 0
  | .cons i a t => encode i (encode (code a) (code t)) + 1

theorem pair_ge_left (i j : Nat) : i≤encode i j := by
  unfold encode
  have ht : ∀ n : Nat, n≤tri n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [tri]; omega
  have := ht (i+j)
  omega

theorem pair_ge_right (i j : Nat) : j≤encode i j := by unfold encode; omega

theorem unpackFields (n : Nat) :
    (Aperture.Batch.decode (Aperture.Batch.decode n).2).1<n+1 ∧
    (Aperture.Batch.decode (Aperture.Batch.decode n).2).2<n+1 := by
  have h := encoded n
  have h' := encoded (Aperture.Batch.decode n).2
  have h1 := pair_ge_right (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2
  have h2 := pair_ge_left (Aperture.Batch.decode (Aperture.Batch.decode n).2).1
    (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
  have h3 := pair_ge_right (Aperture.Batch.decode (Aperture.Batch.decode n).2).1
    (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
  constructor <;> omega

def uncode : Nat → Term
  | 0 => .zero
  | n+1 =>
    let p := Aperture.Batch.decode n
    let q := Aperture.Batch.decode p.2
    .cons p.1 (uncode q.1) (uncode q.2)
termination_by n => n
decreasing_by
  · exact (unpackFields n).1
  · exact (unpackFields n).2

theorem code_uncode (n : Nat) : code (uncode n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [uncode,code]
    | succ n =>
      rw [uncode,code,ih _ (unpackFields n).1,ih _ (unpackFields n).2,encoded,encoded]

theorem uncode_code (t : Term) : uncode (code t)=t := by
  induction t with
  | zero => rw [code,uncode]
  | cons i a t ia it =>
    simp [code,uncode,decoded,ia,it]

theorem code_injective {t u : Term} (h : code t=code u) : t=u := by
  rw [← uncode_code t,← uncode_code u,h]

theorem pair_strict {a b c d : Nat} (h₁ : a<c) (h₂ : b<d) : encode a b<encode c d := by
  unfold encode
  have h := triMono (a+b) (c+d) (by omega)
  omega

theorem code_arg_lt (i : Nat) (a t : Term) : code a<code (.cons i a t) := by
  change code a<encode i (encode (code a) (code t))+1
  have h1 := pair_ge_left (code a) (code t)
  have h2 := pair_ge_right i (encode (code a) (code t))
  omega

theorem code_tail_lt (i : Nat) (a t : Term) : code t<code (.cons i a t) := by
  change code t<encode i (encode (code a) (code t))+1
  have h1 := pair_ge_right (code a) (code t)
  have h2 := pair_ge_right i (encode (code a) (code t))
  omega

/-- Course-of-values table. At stage n the word contains the previous
n results in reverse chronological order. -/
def tableStep (f : PR 2) : PR 2 :=
  inc (pair (two f (.proj 1) (.proj 0)) (.proj 0))

def tablePR (f : PR 2) : PR 1 := .recN .zero (tableStep f)

def table (f : PR 2) : Nat → List Nat
  | 0 => []
  | n+1 => test f n (pack (table f n))::table f n

theorem tableEval (f : PR 2) (n : Nat) : unary (tablePR f) n=pack (table f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tableStep f).eval (cons (unary (tablePR f) n) (cons n Fin.elim0))=_
    simp only [tableStep,runInc,runPair,runTwo]
    change encode (test f n (unary (tablePR f) n)) (unary (tablePR f) n)+1=_
    rw [ih,table,pack]

def tableLookup {n : Nat} (index q w : PR n) : PR n :=
  hd (two (iterate tails) (sub (one pred index) q) w)

theorem lookupEval {n : Nat} (i q w : PR n) (xs : Fin n → Nat) :
    (tableLookup i q w).eval xs =
      ((unpack (w.eval xs))[i.eval xs-1-q.eval xs]?).getD 0 := by
  unfold tableLookup
  rw [runHd,runTwo,runSub,runOne,runPred]
  rw [← pack_unpack (w.eval xs),dropCode]
  have h (l : List Nat) :
      (Aperture.Batch.decode (pack l - 1)).1 = l.headD 0 := by
    cases l <;> simp [pack,decoded,Aperture.Batch.decode]
  rw [h,unpack_pack]
  generalize i.eval xs-1-q.eval xs = z
  generalize unpack (w.eval xs) = l
  induction z generalizing l with
  | zero => cases l <;> rfl
  | succ z ih => cases l with | nil => rfl | cons a l => exact ih l

theorem tableLookupExact (f : PR 2) (i q : Nat) (h : q<i) :
    ((table f i)[i-1-q]?).getD 0=test f q (pack (table f q)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [table]
    by_cases he : q=i
    · subst q; simp
    · have hlt : q<i := by omega
      rw [show i+1-1-q=(i-1-q)+1 by omega]
      exact ih hlt

#print axioms code_uncode
#print axioms uncode_code
#print axioms tableEval
#print axioms tableLookupExact

end ParameterFreeReaders.Buchholz
