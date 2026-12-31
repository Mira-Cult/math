import AddressedCPSCompiler

namespace NativeQuery.NativePrimitiveRecursion
open Aperture.Bridge
open NativeLongAsk (Ty CN)
open NativeQuery.AddressedTypeTranslation NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders

def compilePR {g : Nat} {κ : List Nat} {Γ : List Ty} {n : Nat}
    (p : PR n) (xs : Fin n → Tm g κ Γ CN) : Tm g κ Γ CN :=
  match p with
  | .zero => numeral 0
  | .succ => succNum (xs 0)
  | .proj j => xs j
  | .comp f gs => compilePR f (fun i => compilePR (gs i) xs)
  | .recN b h =>
    let P := PairType CN CN
    let hP : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2) (context g κ) P 0 :=
      pairKind (cnKind _ _) (cnKind _ _)
    let pair : Tm g κ (P::Γ) P := Tm.var 0 rfl
    let ix := fst pair (cnKind _ _) (cnKind _ _)
    let acc := snd pair (cnKind _ _) (cnKind _ _)
    let step := Tm.lam hP
      (mkPair (succNum ix)
        (compilePR h (Fin.cases acc (Fin.cases ix (fun i => (xs i.succ).weak P))))
        (cnKind _ _) (cnKind _ _))
    let init := mkPair (numeral 0) (compilePR b (fun i => xs i.succ)) (cnKind _ _) (cnKind _ _)
    snd (iterate (xs 0) hP step init) (cnKind _ _) (cnKind _ _)
termination_by structural p

/-- A literal finite term for every primitive-recursive numerical
helper; not an external interpreter embedded in the target. -/
theorem typedPR {g : Nat} {κ : List Nat} {Γ : List Ty} {n : Nat}
    (p : PR n) (xs : Fin n → Tm g κ Γ CN) :
    NativeLongAsk.FinitePlan.Numeric.RawTypedFwd (g+2) (context g κ) Γ (compilePR p xs).term CN :=
  (compilePR p xs).typed

#print axioms compilePR
#print axioms typedPR
end NativeQuery.NativePrimitiveRecursion
