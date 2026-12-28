import ArithmeticCoding.Numeric

/-!
A literal index generator for a *unary program*, not a universal
primitive recursive evaluator. Input: a proof number. Output: ordinary
constructor syntax for the primitive recursive sequence program with
this number substituted into its second port. The ambient arity is
fixed; an intermediate arity is stored at each composition node.
-/

namespace Aperture.Graded.PrimitiveDescent.Index
open Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (unary one two pair inc constant runTwo runConstant runPair runInc)

def serial : {n : Nat} → PR n → Nat
  | _, .zero => encode 0 0
  | _, .succ => encode 1 0
  | _, .proj i => encode 2 i.val
  | _, .comp (m:=m) f xs =>
    encode 3 (encode m (encode (serial f) (pack (List.ofFn fun i => serial (xs i)))))
  | _, .recN a b => encode 4 (encode (serial a) (serial b))

theorem encEq {x y u v} : encode x y = encode u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have t := congrArg decode h
    simpa only [decoded,Prod.mk.injEq] using t
  · rintro ⟨rfl,rfl⟩;rfl


theorem asVec {n} (x y : Fin n → Nat) (h : pack (List.ofFn x) = pack (List.ofFn y)) :
    x = y := by
  have e := congrArg unpack h
  rw [unpack_pack,unpack_pack] at e
  funext i
  have hi : i.val < (List.ofFn x).length := by simpa only [List.length_ofFn] using i.isLt
  have hj : i.val < (List.ofFn y).length := by simpa only [List.length_ofFn] using i.isLt
  have eq : (List.ofFn x)[i.val] = (List.ofFn y)[i.val] := by simp only [e]
  simpa only [List.getElem_ofFn] using eq

theorem serial_inj {n} (p q : PR n) (h : serial p = serial q) : p = q := by
  induction p <;> cases q <;> simp only [serial,encEq] at h <;> first | rfl | omega | skip
  case proj.proj => rw [Fin.ext h.2]
  case comp.comp =>
    rename_i n m f xs ihf ihxs k g ys
    obtain ⟨_,rfl,hf,hxs⟩ := h
    have a := asVec _ _ hxs
    have b : xs = ys := by
      funext i
      exact ihxs i _ (congrFun a i)
    rw [ihf _ hf,b]
  case recN.recN =>
    rename_i n x y hx hy a b
    rw [hx _ h.2.1,hy _ h.2.2]

def compileN : PR 1 := .recN .zero
  (pair (constant 3) (pair (constant 1)
    (pair (constant (encode 1 0)) (inc (pair (.proj 0) .zero)))))

theorem compileSpec (n : Nat) : unary compileN n = serial (constant (n:=1) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let xs := cons (unary compileN n) (cons n Fin.elim0)
    change (pair (constant 3) (pair (constant 1)
      (pair (constant (encode 1 0)) (inc (pair (.proj 0) .zero))))).eval xs = _
    simp only [runPair,runConstant,constant,inc,one,serial,List.ofFn_succ,List.ofFn_zero,
      pack,PR.eval,xs,cons,Fin.cases_zero,ih]

def close (f : PR 2) (x : Nat) : PR 1 := two f (.proj 0) (constant x)

theorem closeSpec (f : PR 2) (x n : Nat) : unary (close f x) n = test f n x := by
  unfold unary close
  rw [runTwo,runConstant]
  rfl

def instantiate : PR 2 :=
  pair (constant 3) (pair (constant 2) (pair (.proj 0)
    (inc (pair (constant (encode 2 0)) (inc (pair (one compileN (.proj 1)) .zero))))))

theorem instantiateSpec (f : PR 2) (x : Nat) :
    test instantiate (serial f) x = serial (close f x) := by
  unfold test instantiate close two
  simp only [runPair,runConstant,runInc,Aperture.Code.runOne,compileSpec,
    serial,List.ofFn_succ,List.ofFn_zero,pack,PR.eval,cons,Fin.cases_zero,Fin.cases_succ]
  rfl


/-- The code of f is a fixed constant. There is no interpreter. -/
def printAt (f : PR 2) : PR 1 := two instantiate (constant (serial f)) (.proj 0)

theorem printSpec (f : PR 2) (x : Nat) :
    unary (printAt f) x = serial (close f x) := by
  unfold printAt unary
  rw [runTwo,runConstant]
  exact instantiateSpec f x

/-- A program of the stated arity with this index exists, and its successive
    outputs strictly decrease in the indicated comparison. -/
def Descends (c : PR 2) (i : Nat) :=
  ∃ e : PR 1, serial e = i ∧ ∀ n, test c (unary e (n+1)) (unary e n) = 1

theorem specialize (c f : PR 2) (x : Nat)
    (h : ∀ n, test c (test f (n+1) x) (test f n x) = 1) :
    Descends c (unary (printAt f) x) := by
  refine ⟨close f x,(printSpec _ _).symm,fun n => ?_⟩
  rw [closeSpec,closeSpec]
  exact h n

#print axioms serial_inj
#print axioms instantiateSpec
#print axioms printSpec
end Aperture.Graded.PrimitiveDescent.Index
