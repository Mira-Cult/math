import NativeRawRosterCode
import ArithmeticCodingMathlib.LiteralPRSound

namespace NativeQuery.NativeUniformChartComputable
open Aperture Aperture.Bridge Aperture.MarkerAddress Aperture.ComputabilityBridge
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.NativeIntrinsicBlockRank NativeQuery.NativeRawRosterCode

/-- Both the initial root and numerical address are live arguments. -/
theorem validChartPrim (M : Interface) : Primrec₂ (validCode M) := by
  let s : Nat×Nat→Nat := fun p => test (checkStatusPR M) (p.2-2) p.1
  have hs : Primrec s := (binaryPrim (checkStatusPR M)).comp
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)) Primrec.fst
  have h : Primrec (fun p : Nat×Nat => decide (p.2<2 ∨ s p ≠ 0)) :=
    ((Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).or
      (Primrec.eq.comp hs (Primrec.const 0)).not).decide
  refine Primrec₂.mk (h.of_eq ?_)
  intro p
  obtain ⟨q,n⟩:=p
  by_cases e : n<2
  · simp [validCode,e]
  · have k := checkStatusExact M (decodePath n) q
    rw [rawCode n (by omega)] at k
    simp only [s,k,validCode,e,decide_false,Bool.false_or,valid]
    cases check M q (decodePath n) <;> simp

theorem beforeChartPrim (M : Interface) :
    Primrec (fun p : Nat×Nat×Nat => beforeCode M p.1 p.2.1 p.2.2) := by
  let a : Nat×Nat×Nat→Nat := fun p=>p.2.1
  let b : Nat×Nat×Nat→Nat := fun p=>p.2.2
  let ha : Primrec a := Primrec.fst.comp Primrec.snd
  let hb : Primrec b := Primrec.snd.comp Primrec.snd
  let va := (validChartPrim M).comp Primrec.fst ha
  let vb := (validChartPrim M).comp Primrec.fst hb
  have hidx : Primrec (fun p : Nat×Nat×Nat =>
      decide (test indexComparePR (a p-2) (b p-2)=1)) :=
    (Primrec.eq.comp ((binaryPrim indexComparePR).comp
      (Primrec.nat_sub.comp ha (Primrec.const 2))
      (Primrec.nat_sub.comp hb (Primrec.const 2))) (Primrec.const 1)).decide
  have hless := (Primrec.nat_lt.comp ha hb).decide
  have h : Primrec (fun p : Nat×Nat×Nat =>
      if validCode M p.1 (a p) then
        if validCode M p.1 (b p) then
          if a p<2 then decide (a p<b p) else
            if b p<2 then false else decide (test indexComparePR (a p-2) (b p-2)=1)
        else false
      else validCode M p.1 (b p) || decide (a p<b p)) :=
    Primrec.ite (Primrec.eq.comp va (Primrec.const true)) (Primrec.ite (Primrec.eq.comp vb (Primrec.const true))
      (Primrec.ite (Primrec.nat_lt.comp ha (Primrec.const 2)) hless
        (Primrec.ite (Primrec.nat_lt.comp hb (Primrec.const 2)) (Primrec.const false) hidx))
      (Primrec.const false)) (((Primrec.eq.comp vb (Primrec.const true)).or (Primrec.nat_lt.comp ha hb)).decide)
  refine h.of_eq ?_
  intro p
  obtain ⟨q,x,y⟩:=p
  by_cases hx : validCode M q x <;> by_cases hy : validCode M q y
  <;> simp [a,b,beforeCode,hx,hy]
  by_cases ex : x≤1 <;> by_cases ey : y≤1 <;> simp [ex,ey]
  have e := indexCompareExact (decodePath x) (decodePath y)
  rw [rawCode x (by omega),rawCode y (by omega)] at e
  simp [e]

/-- Only the roster-entry operation can contribute non-primitive work.
All subsequent domain and comparison tests use the fixed numerical
chart checker with the computed root as an ordinary argument. -/
theorem nameTestsComputable {g : Nat} (R : RootRoster g) (hr : Computable R.entry) :
    Computable (fun n : Nat => validAddress R n.unpair) ∧
    Computable₂ (fun a b : Nat => addressLess R a.unpair b.unpair) := by
  constructor
  · have hx : Computable (fun n : Nat=>n.unpair.1) := Computable.fst.comp Computable.unpair
    have hy : Computable (fun n : Nat=>n.unpair.2) := Computable.snd.comp Computable.unpair
    have h0 : Computable (fun n : Nat=>decide (n.unpair.2=0)) :=
      ((Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp.comp hy)
    have h1 : Computable₂ (fun n c : Nat=>validCode markerNative c n.unpair.2) :=
      ((validChartPrim markerNative).to_comp.comp Computable.snd (hy.comp Computable.fst)).to₂
    refine (Computable.option_casesOn (hr.comp hx) h0 h1).of_eq ?_
    intro n
    unfold validAddress
    cases R.entry n.unpair.1 <;> rfl
  · let A := Nat×Nat
    let x : A→Nat×Nat := fun p=>p.1.unpair
    let y : A→Nat×Nat := fun p=>p.2.unpair
    have hx : Computable x := Computable.unpair.comp Computable.fst
    have hy : Computable y := Computable.unpair.comp Computable.snd
    have xa := Computable.fst.comp hx
    have ya := Computable.fst.comp hy
    have xb := Computable.snd.comp hx
    have yb := Computable.snd.comp hy
    have ht : Computable (fun p : A =>
      match R.entry (y p).1 with
      | none=>false
      | some c=>beforeCode markerNative c (x p).2 (y p).2) :=
      (Computable.option_casesOn (hr.comp ya) (Computable.const false)
        (((beforeChartPrim markerNative).to_comp.comp
          (Computable.snd.pair ((xb.comp Computable.fst).pair (yb.comp Computable.fst)))).to₂)).of_eq
          (fun p=>by cases R.entry (y p).1 <;> rfl)
    have less : Computable (fun p : A=>decide ((x p).1<(y p).1)) :=
      (Primrec.nat_lt.decide.to_comp).comp xa ya
    have equal : Computable (fun p : A=>decide ((x p).1=(y p).1)) :=
      (Primrec.eq.decide.to_comp).comp xa ya
    refine Computable₂.mk ((Computable.cond less (Computable.const true)
      (Computable.cond equal ht (Computable.const false))).of_eq ?_)
    intro p
    unfold addressLess
    by_cases h : (x p).1<(y p).1 <;> by_cases e : (x p).1=(y p).1 <;> simp [h,e,x,y] at *; rfl

#print axioms nameTestsComputable
#print axioms validChartPrim
#print axioms beforeChartPrim
end NativeQuery.NativeUniformChartComputable
