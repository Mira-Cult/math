import NativeSelectedSemantics
import NativePrefixNumerics

namespace NativeQuery.NativeSelectedSemantics
open NativeLongAsk NativeLazyReceipt
open NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.NativeAnnotationErasure NativeQuery.NativePrimitiveRecursion
open Aperture.Bridge
open NativeQuery.NativeChronologicalOracle NativeQuery.NativePrefixNumerics
open NativeQuery.AddressedTypeTranslation
open NativeQuery.NativeStreamTrace
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Pure.Online (saved)

def rawUnary (p : PR 1) (x : Term) : Term := rawPR p (Fin.cases x Fin.elim0)
def rawBinary (p : PR 2) (x y : Term) : Term := rawPR p (Fin.cases x (Fin.cases y Fin.elim0))

theorem rawUnarySub (p : PR 1) (x : Term) (s : Nat→Term) :
    (rawUnary p x).sub s=rawUnary p (x.sub s) := by
  unfold rawUnary
  rw [rawPRSub]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) i

theorem rawBinarySub (p : PR 2) (x y : Term) (s : Nat→Term) :
    (rawBinary p x y).sub s=rawBinary p (x.sub s) (y.sub s) := by
  unfold rawBinary
  rw [rawPRSub]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i

theorem rawUnaryRep (p : PR 1) {x n} (h : ShapeNumRep n x) :
    ShapeNumRep (unary p n) (rawUnary p x) := by
  apply rawPRShapeRep
  intro i
  refine Fin.cases h (fun j=>Fin.elim0 j) i

theorem rawBinaryRep (p : PR 2) {x y m n}
    (hx : ShapeNumRep m x) (hy : ShapeNumRep n y) :
    ShapeNumRep (test p m n) (rawBinary p x y) := by
  apply rawPRShapeRep
  intro i
  exact Fin.cases hx (fun j=>Fin.cases hy (fun k=>Fin.elim0 k) j) i

theorem unaryNTerm {g κ Γ} (p : PR 1) (x : Tm g κ Γ CN) :
    (unaryN p x).term=rawUnary p x.term := by
  unfold unaryN rawUnary
  rw [compilePRTerm]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) i

theorem binaryNTerm {g κ Γ} (p : PR 2) (x y : Tm g κ Γ CN) :
    (binaryN p x y).term=rawBinary p x.term y.term := by
  unfold binaryN rawBinary
  rw [compilePRTerm]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i

theorem ifZeroTerm {g κ Γ} (x y z : Tm g κ Γ CN) :
    (ifZero x y z).term=rawIfZero x.term y.term z.term := by
  rfl

def rawOneBody (p : PR 2) (y k s : Term) : Term :=
  rawIfZero (rawBinary (failure p) y s)
    (.app (.app k (NativeLongAsk.numeral 0)) (rawBinary prefixAppend y s))
    (rawUnary failedIndex s)

def rawOneStep (p : PR 2) : Term :=
  .lam CN (.lam (C CN) (.ask (.lam CN (rawOneBody p (.var 0) (.var 1) (.var 2)))))

theorem oneStepTerm {g κ Γ} (p : PR 2) :
    (oneStep (g:=g) (κ:=κ) (Γ:=Γ) p).term=rawOneStep p := by
  let Δ := CN::C CN::CN::Γ
  let y : Tm g κ Δ CN := Tm.var 0 rfl
  let k : Tm g κ Δ (C CN) := Tm.var 1 rfl
  let s : Tm g κ Δ CN := Tm.var 2 rfl
  let test := binaryN (failure p) y s
  let success := Tm.app (Tm.app k (NativeChurchBuilders.numeral 0)) (binaryN prefixAppend y s)
  let bad := unaryN failedIndex s
  have e : (ifZero test success bad).term = rawOneBody p (.var 0) (.var 1) (.var 2) := by
    rw [ifZeroTerm]
    unfold test success bad rawOneBody
    rw [binaryNTerm,unaryNTerm]
    simp [Tm.app,binaryNTerm,numeralBuilderTerm,y,k,s,Tm.var]
  change Term.lam CN (.lam (C CN) (.ask (.lam CN (ifZero test success bad).term))) = rawOneStep p
  rw [e]
  rfl

theorem rawOneBodySub (p : PR 2) (y k s : Term) (e : Nat→Term) :
    (rawOneBody p y k s).sub e=rawOneBody p (y.sub e) (k.sub e) (s.sub e) := by
  simp [rawOneBody,rawIfZeroSub,rawUnarySub,rawBinarySub,Term.sub,canonicalNumeralSub]

theorem rawOneStepApply (p : PR 2) {s k : Term} (vs : Value s) (vk : Value k) (r : Nat→Nat) (i : Nat) :
    Trace r i (.app (.app (rawOneStep p) s) k) (i+1)
      (rawOneBody p (NativeLongAsk.numeral (r i)) k s) := by
  let body := rawOneBody p (.var 0) (.var 1) (.var 2)
  have h1 := silentBeta CN (.lam (C CN) (.ask (.lam CN body))) vs
  have h1' : Silent (.app (rawOneStep p) s)
      (.lam (C CN) (.ask (.lam CN (rawOneBody p (.var 0) (.var 1) ((s.ren (·+1)).ren (·+1)))))) := by
    simpa [rawOneStep,body,Term.plug,Term.sub,Term.upSub,rawOneBodySub,Term.ren] using h1
  have es : s.sub (fun i=>Term.ren (·+1) (Term.var i)) = s.ren (·+1) := by
    change s.sub (fun i=>Term.var (i+1)) = _
    rw [←termSubRen s (·+1) Term.var,termSubId]
  let b := rawOneBody p (.var 0) (.var 1) ((s.ren (·+1)).ren (·+1))
  have h2 := silentBeta (C CN) (.ask (.lam CN b)) vk
  have h2' : Silent (.app (.lam (C CN) (.ask (.lam CN b))) k)
      (.ask (.lam CN (rawOneBody p (.var 0) (k.ren (·+1)) (s.ren (·+1))))) := by
    simpa [b,Term.plug,Term.sub,Term.upSub,rawOneBodySub,termSubRen,termSubId,es] using h2
  let f := Term.lam CN (rawOneBody p (.var 0) (k.ren (·+1)) (s.ren (·+1)))
  have h3 : Trace r i (.ask f) (i+1) (.app f (NativeLongAsk.numeral (r i))) :=
    askReply (.lam _ _)
  have h4 := silentBeta CN (rawOneBody p (.var 0) (k.ren (·+1)) (s.ren (·+1)))
      (Value.gen .star _ : Value (NativeLongAsk.numeral (r i)))
  have h4' : Silent (.app f (NativeLongAsk.numeral (r i))) (rawOneBody p (NativeLongAsk.numeral (r i)) k s) := by
    simpa [f,Term.plug,rawOneBodySub,Term.sub,termSubRen,termSubId,NativeLongAsk.numeral] using h4
  exact traceTrans (fromSilent (silentTrans (silentAppL h1' k) h2')) (traceTrans h3 (fromSilent h4'))

#print axioms rawOneStepApply


theorem rawOneStepResult (p : PR 2) (xs : List Nat) (r : Nat→Nat) {s k : Term}
    (hs : ShapeNumValue (saved xs) s) (vk : Value k) :
    let i := xs.length
    if Aperture.Pure.Online.ok (test p) xs (r i) then
      ∃ u s', Trace r i (.app (.app (rawOneStep p) s) k) (i+1) u ∧
        shape u=shape (.app (.app k (NativeLongAsk.numeral 0)) s') ∧
        ShapeNumRep (saved (xs++[r i])) s'
    else
      ∃ u, Trace r i (.app (.app (rawOneStep p) s) k) (i+1) u ∧
        ShapeNumRep (i-1) u := by
  dsimp only
  let i := xs.length
  let y := NativeLongAsk.numeral (r i)
  have hy : ShapeNumRep (r i) y := (canonicalNumRep _).shapeRep
  have ht := rawBinaryRep (failure p) hy hs.rep
  rw [failureOK] at ht
  have ha := rawOneStepApply p hs.value vk r i
  by_cases h : Aperture.Pure.Online.ok (test p) xs (r i)
  · rw [ite_eq_left h] at ht ⊢
    obtain ⟨u,hu,eu⟩ := rawIfZeroShapeRun (y:=.app (.app k (NativeLongAsk.numeral 0))
      (rawBinary prefixAppend y s)) (z:=rawUnary failedIndex s) ht
    have hnum := rawBinaryRep prefixAppend hy hs.rep
    rw [appendOK] at hnum
    exact ⟨u,_,traceTrans ha (fromSilent hu),by simpa using eu,hnum⟩
  · rw [ite_eq_right h] at ht ⊢
    obtain ⟨u,hu,eu⟩ := rawIfZeroShapeRun (y:=.app (.app k (NativeLongAsk.numeral 0))
      (rawBinary prefixAppend y s)) (z:=rawUnary failedIndex s) ht
    have hnum := rawUnaryRep failedIndex hs.rep
    rw [failedIndexOK] at hnum
    exact ⟨u,traceTrans ha (fromSilent hu),hnum.congr (by simpa using eu)⟩

#print axioms rawOneStepResult


theorem shapeNumEliminate {n : Nat} {t : Term} (h : ShapeNumRep n t) (A : Ty)
    {f x y : Term} (vf : Value f) (vx : Value x) (iter : ValueIteration f n x y) :
    ∃ u, Silent (.app (.app (.spec t A) f) x) u ∧ shape u=shape y := by
  obtain ⟨v,hv,e⟩ := h
  exact shapeSilent (numEliminate hv A vf vx iter) _ (by simp [shape,e])

theorem oneStepResult {g κ Γ} (p : PR 2) (xs : List Nat) (r : Nat→Nat) {s k : Term}
    (hs : ShapeNumValue (saved xs) s) (vk : Value k) :
    let i := xs.length
    if Aperture.Pure.Online.ok (test p) xs (r i) then
      ∃ u s', Trace r i (.app (.app (oneStep (g:=g) (κ:=κ) (Γ:=Γ) p).term s) k) (i+1) u ∧
        shape u=shape (.app (.app k (NativeLongAsk.numeral 0)) s') ∧
        ShapeNumRep (saved (xs++[r i])) s'
    else
      ∃ u, Trace r i (.app (.app (oneStep (g:=g) (κ:=κ) (Γ:=Γ) p).term s) k) (i+1) u ∧
        ShapeNumRep (i-1) u := by
  rw [oneStepTerm]
  exact rawOneStepResult p xs r hs vk

#print axioms shapeNumEliminate
#print axioms oneStepResult

end NativeQuery.NativeSelectedSemantics
