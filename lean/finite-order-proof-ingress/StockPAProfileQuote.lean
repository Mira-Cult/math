import StockNumSupportQuote

/-! Exact superscript-free T+L meter for all symbolic PA proof heads.
The constant table is computed by their constructor/profile equations;
none of the values depend on the original ambient ordered bracket. -/
namespace StockPAProfileQuote
open Z3Source RichGentzen
open StockPALeavesSymbolicSix
open StockPALeavesSymbolicThree (natOuter impF impT numberFromZero numberZero moveClose)
open StockLegacyNumericQuote (trees lines lineNodes identityNumber)
open StockNumberProfileCore StockNumberProfileAuthored

def expr (v : E) : Profile → Nat
  | p => match v with
    | .zero => p.start
    | .succ a => expr a p + p.step
    | .add a b => expr b (shiftProfile p (expr a p))
    | .mul a b => expr b (scaleProfile p (expr a))
    | _ => fromOld p
termination_by structural v

theorem structural (v : E) {q : Tester} {p : Profile}
    (ok : Fits q p) (C : Br) {done : Finish} {n : Nat} (h : Fixed done n) :
    cost (numProgram v q C done) = expr v p+n := by
  induction v generalizing q p C done n
  all_goals try exact oldNumber (done := done) (n := n) ok _ C h
  case zero => exact ok.start C done n h
  case succ a ih =>
    let k : Finish := fun D => q.step a D done
    have H : Fixed k (p.step+n) := fun D => ok.step a D done n h
    simp only [numProgram,expr]
    change cost (numProgram a q C k) = _
    rw [ih ok C H]
    omega
  case add a b il ir =>
    have old : ∀ D k m, Fixed k m → cost (numProgram a q D k) = expr a p+m :=
      fun D k m K => il ok D K
    simp only [numProgram,expr]
    exact ir (checkShift ok a old) C h
  case mul a b il ir =>
    have old : ∀ (s : Tester) (w : Profile), Fits s w → ∀ D k m, Fixed k m →
        cost (numProgram a s D k) = expr a w+m :=
      fun s w Q D k m H => il Q D H
    simp only [numProgram,expr]
    exact ir (checkScale ok a old) C h

theorem numberExact (C : Br) (v : E) :
    cost (number C v) = 7+expr v ⟨false,0,5,11⟩ := by
  have q (E' : E) (D : Br) :
      cost (numProgram v (base E') D (fun _ => close (base E') v)) =
        expr v ⟨false,0,5,11⟩+1 := structural v (checkBase E') D (fun _ => closed _ _)
  simp [number,q] <;> omega

theorem openNatCount (C : Br) (raw : E) (f : E → Br → Tree) {q : Nat}
    (h : ∀ x D, cost (f x D) = q) :
    cost (natOuter C raw f) = 4+q := by
  simp [natOuter,h] <;> omega

def quote : PAAxiom → Nat
  | .succNeZero => 9
  | .succInj => 126
  | .addZero => 130
  | .addSucc => 349
  | .mulZero => 35
  | .mulSucc => 593

open StockPALeavesSymbolicThree (succNe addZ mulZ)

theorem exact (C : Br) (a : PAAxiom) : cost (kit C a) = quote a := by
  cases a
  · simp [kit,succNe,natOuter,quote,cost,trees,lines,lineNodes,impF]
  · simp [kit,succInj,natOuter,quote,(identityNumber _ _).1,(identityNumber _ _).2,
      cost,trees,lines,impF,lineNodes]
  · have idNumber (x : E) (D : Br) : cost (StockCanonicalSpec.identity (.number x) D) = 54 := by
      simp [cost,(identityNumber _ _).1,(identityNumber _ _).2]
    simp [kit,addZ,natOuter,quote,idNumber,StockNumSupportQuote.moved,lineNodes]
  · simp [kit,arithmeticSucc,eqProof,natOuter,quote,numberExact,expr,fromOld,bit,shiftProfile,lineNodes]
  · simp [kit,mulZ,natOuter,quote,numberFromZero,numberZero,moveClose,impT,impF,
      cost,trees,lines,lineNodes]
  · simp [kit,arithmeticSucc,eqProof,natOuter,quote,numberExact,expr,fromOld,bit,shiftProfile,scaleProfile,lineNodes]

#print axioms structural
#print axioms exact
end StockPAProfileQuote
