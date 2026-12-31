import NativePrimitiveRecursion

/-! Actual finite native term implementation of a chronological
numerical oracle. The numerical state is (length, reverse-prefix);
only one selected ask extends it. The continuation is bypassed on a
failed edge. This module certifies syntax/typing, not yet full runtime
simulation of every prefix. -/
namespace NativeQuery.NativeChronologicalOracle
open Aperture.Bridge Aperture.Code
open NativeLongAsk (Ty CN)
open NativeQuery.AddressedTypeTranslation NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.NativePrimitiveRecursion

def prefixSize : PR 1 := first
def prefixLast : PR 1 := hd (one second (.proj 0))
def prefixAppend : PR 2 :=
  pair (inc (one first (.proj 1))) (inc (pair (.proj 0) (one second (.proj 1))))
def prefixLookup : PR 2 :=
  hd (two (iterate tails) (sub (one pred (one first (.proj 1))) (.proj 0)) (one second (.proj 1)))
def missing : PR 2 := sub (.proj 0) (one first (.proj 1))
def failure (p : PR 2) : PR 2 :=
  chooseZero (one first (.proj 1)) .zero
    (eqIf (two p (.proj 0) (one prefixLast (.proj 1))) (constant 1) .zero (constant 1))
def failedIndex : PR 1 := one pred prefixSize

variable {g : Nat} {κ : List Nat} {Γ : List Ty}

def unaryN (p : PR 1) (x : Tm g κ Γ CN) : Tm g κ Γ CN :=
  compilePR p (Fin.cases x Fin.elim0)

def binaryN (p : PR 2) (x y : Tm g κ Γ CN) : Tm g κ Γ CN :=
  compilePR p (Fin.cases x (Fin.cases y Fin.elim0))

/-- Delayed Church conditional: when x is zero, run the first branch;
otherwise run the second. The unused branch is under a lambda. -/
def ifZero (x y z : Tm g κ Γ CN) : Tm g κ Γ CN := by
  let Th := Ty.arr CN CN
  have hTh : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2) (context g κ) Th 0 :=
    .arr (cnKind _ _) (cnKind _ _)
  let onZero := Tm.lam (cnKind g (context g κ)) (y.weak CN)
  let onSucc := Tm.lam (cnKind g (context g κ)) (z.weak CN)
  let step := Tm.lam hTh (onSucc.weak Th)
  exact Tm.app (NativeChurchBuilders.iterate x hTh step onZero) (numeral 0)

/-- Paper (Q) in the actual raw typed syntax, using all helper
operations as compiled Church programs. -/
def oneStep (p : PR 2) : Tm g κ Γ (M CN) := by
  let K := C CN
  let Δ := CN::K::CN::Γ
  let y : Tm g κ Δ CN := Tm.var 0 rfl
  let k : Tm g κ Δ K := Tm.var 1 rfl
  let s : Tm g κ Δ CN := Tm.var 2 rfl
  let test := binaryN (failure p) y s
  let success := Tm.app (Tm.app k (numeral 0)) (binaryN prefixAppend y s)
  let bad := unaryN failedIndex s
  exact Tm.lam (cnKind _ _) (Tm.lam (cKind (cnKind _ _))
    (Tm.ask (Tm.lam (cnKind _ _) (ifZero test success bad))))

/-- Fill only the requested numerical prefix length. The iteration
builds suspended state transformations and then executes them. -/
def fill (p : PR 2) (l : Tm g κ Γ CN) : Tm g κ Γ (M CN) := by
  let K := C CN
  let Δ := K::CN::Γ
  let s : Tm g κ Δ CN := Tm.var 1 rfl
  let k : Tm g κ Δ K := Tm.var 0 rfl
  let count := binaryN missing ((l.weak CN).weak K) s
  let A := M CN
  have hA := mKind (cnKind g (context g κ))
  let step : Tm g κ Δ (.arr A A) := Tm.lam hA
    (bind (Tm.var 0 rfl) (Tm.lam (cnKind _ _) (oneStep p))
      (cnKind _ _) (cnKind _ _))
  let m := NativeChurchBuilders.iterate count hA step (eta (numeral 0) (cnKind _ _))
  exact Tm.lam (cnKind _ _) (Tm.lam (cKind (cnKind _ _)) (Tm.app (Tm.app m s) k))

/-- The numerical-address oracle slot of the actual CPS compiler. A
cached address causes no ask; filling extends to i+1, then returns
that exact indexed value. -/
def oracle (p : PR 2) : Tm g κ Γ (.arr CN (M CN)) := by
  let K := C CN
  let Δ := K::CN::CN::CN::Γ
  let k : Tm g κ Δ K := Tm.var 0 rfl
  let s : Tm g κ Δ CN := Tm.var 1 rfl
  let i : Tm g κ Δ CN := Tm.var 3 rfl
  let read := Tm.lam (cnKind _ _) (Tm.lam (cnKind _ _) (Tm.lam (cKind (cnKind _ _))
    (Tm.app (Tm.app k (binaryN prefixLookup i s)) s)))
  exact Tm.lam (cnKind _ _) (bind (fill p (succNum (Tm.var 0 rfl))) read (cnKind _ _) (cnKind _ _))

/-- The actual final fill of paper Appendix C; no source term or
arithmetic helper is delegated to an abstract semantic oracle. -/
def finalK (p : PR 2) : Tm g κ Γ (C CN) := by
  let Δ := CN::CN::Γ
  let s : Tm g κ Δ CN := Tm.var 0 rfl
  let m : Tm g κ Δ CN := Tm.var 1 rfl
  let nextK : Tm g κ Δ (C CN) :=
    Tm.lam (cnKind _ _) (Tm.lam (cnKind _ _) (Tm.var 3 rfl))
  exact Tm.lam (cnKind _ _) (Tm.lam (cnKind _ _)
    (Tm.app (Tm.app (fill p (succNum (succNum m))) s) nextK))

def launch (p : PR 2) (t : Tm g [] [.arr CN (M CN)] (M CN)) : Tm g [] [] CN :=
  let m := Tm.app (Tm.lam (.arr (cnKind _ _) (mKind (cnKind _ _))) t) (oracle p)
  Tm.app (Tm.app m (numeral 0)) (finalK p)

/-- Actual raw source term built from every accepted literal Stock
well-ordering proof. The compiler is executable and produces the
native chronological oracle implementation as well as the proof term. -/
def proofReader {n : Nat} (i : Aperture.Tier.Source.Target.Input n) : Tm (n-2) [] [] CN :=
  launch i.code (NativeQuery.AddressedCPSCompiler.compiledSource i)

theorem readerTyped {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    NativeLongAsk.FinitePlan.Numeric.RawTypedFwd (n-2+2) (context (n-2) []) [] (proofReader i).term CN :=
  (proofReader i).typed

#print axioms oneStep
#print axioms fill
#print axioms oracle
#print axioms proofReader
#print axioms readerTyped
end NativeQuery.NativeChronologicalOracle
