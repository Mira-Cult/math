import SourceProofTransport.Source.StockNumberProfileCore

/-! Exact source-directed completion sizes of the linked Number proof
program. Profile reconstruction counts both passive tester obligations.
No Count function invokes any original Tree-to-Tree material generator. -/
namespace StockNumberProfileAuthored
open Z3Source RichGentzen
open StockPALeavesSymbolicSix
open StockPALeavesSymbolicThree (impT impF)
open StockLegacyNumericQuote (lineNodes)
open StockNumberProfileCore
open StockScopedLinkedNumber (Layout program)

theorem enT (q : Tester) (a : E) (C : Br) {k : Finish} {n : Nat} (h : Fixed k n) :
    cost (enterT q a C k) = bit q.drawn+n := by
  cases g : q.drawn <;> simp [enterT,bit,g,h _]
theorem enF (q : Tester) (a : E) (C : Br) {k : Finish} {n : Nat} (h : Fixed k n) :
    cost (enterF q a C k) = bit q.drawn+n := by
  cases g : q.drawn <;> simp [enterF,bit,g,h _]

theorem withMove {q : Tester} {p : Profile} (ok : Fits q p)
    (a b : E) (d : Line) (C : Br) :
    cost (enterT q a C (fun C' => enterF q b C' (fun C'' =>
      q.move a b d C'' (fun _ => close q b)))) =
        2*bit p.drawn+p.move+lineNodes d+1 := by
  have inner : Fixed (fun C'' => q.move a b d C'' (fun _ => close q b)) (p.move+lineNodes d+1) :=
    fun D => ok.move a b d D _ _ (fun _ => closed _ _)
  have outer : Fixed (fun C' => enterF q b C' (fun C'' => q.move a b d C'' (fun _ => close q b)))
      (bit q.drawn+(p.move+lineNodes d+1)) := fun D => enF q b D inner
  rw [enT q a C outer,ok.drawn]
  omega

theorem withStart {q : Tester} {p : Profile} (ok : Fits q p) (C : Br) :
    cost (enterF q .zero C (fun D => q.start D (fun _ => close q .zero))) = bit p.drawn+p.start+1 := by
  have inner : Fixed (fun D => q.start D (fun _ => close q .zero)) (p.start+1) :=
    fun D => ok.start D _ _ (fun _ => closed _ _)
  rw [enF q .zero C inner,ok.drawn]
  omega

theorem withStep {q : Tester} {p : Profile} (ok : Fits q p) (a : E) (C : Br) :
    cost (enterT q a C (fun F => enterF q (.succ a) F (fun F' =>
      q.step a F' (fun _ => close q (.succ a))))) = 2*bit p.drawn+p.step+1 := by
  have start : Fixed (fun F' => q.step a F' (fun _ => close q (.succ a))) (p.step+1) :=
    fun D => ok.step a D _ _ (fun _ => closed _ _)
  have middle : Fixed (fun F => enterF q (.succ a) F (fun F' => q.step a F' (fun _ => close q (.succ a))))
      (bit q.drawn+(p.step+1)) := fun D => enF q (.succ a) D start
  rw [enT q a C middle,ok.drawn]
  omega

theorem inv {q : Tester} {p : Profile} (ok : Fits q p) (C : Br) :
    cost (invBranch q C) = 17+4*bit p.drawn+2*p.move := by
  simp [invBranch,withMove ok,lineNodes]
  omega

theorem ind {q : Tester} {p : Profile} (ok : Fits q p) (C : Br) :
    cost (indBranch q C) = 7+3*bit p.drawn+p.start+p.step := by
  simp [indBranch,withStart ok,withStep ok]
  omega

def fromOld (p : Profile) : Nat := 29+8*bit p.drawn+2*p.move+p.start+p.step

theorem oldNumber {q : Tester} {p : Profile} (ok : Fits q p) (a : E) (C : Br)
    {done : Finish} {n : Nat} (h : Fixed done n) :
    cost (fromOldNumber a q C done) = fromOld p+n := by
  simp [fromOldNumber,guardBranch,inv ok,ind ok,enT _ _ _ h,ok.drawn,fromOld]
  omega

def ready (L : Layout) (t : NumTm) : Prop :=
  ∀ i ∈ StockScopedNumber.uses t, L[i]?.isSome = true

def authored (ν : Names) (L : Layout) : NumTm → Profile → Nat
  | .var i => fun p =>
    match L[i]? with
    | none => 1
    | some b =>
      fromOld p + if b.atSource = ν .nat i then 0 else p.move+lineNodes b.toTarget
  | .zero => fun p => p.start
  | .succ a => fun p => authored ν L a p+p.step
  | .add a b => fun p => authored ν L b (shiftProfile p (authored ν L a p))
  | .mul a b => fun p => authored ν L b (scaleProfile p (authored ν L a))
termination_by structural t => t

theorem varCost (ν : Names) (L : Layout) (i : Nat)
    (hit : (L[i]?).isSome = true) {q : Tester} {p : Profile} (ok : Fits q p)
    (C : Br) {done : Finish} {n : Nat} (h : Fixed done n) :
    cost (program ν L (.var i) q C done) = authored ν L (.var i) p+n := by
  cases chosen : L[i]? with
  | none => simp [chosen] at hit
  | some b =>
    simp only [program,authored,chosen]
    by_cases e : b.atSource = ν .nat i
    · rw [ite_eq_left e,ite_eq_left e,Nat.add_zero]
      exact oldNumber (done := done) (n := n) ok b.atSource C h
    · rw [ite_eq_right e,ite_eq_right e]
      let next : Finish := fun D => q.move b.atSource (ν .nat i) b.toTarget D done
      have further : Fixed next (p.move+lineNodes b.toTarget+n) := fun D => ok.move _ _ _ D done n h
      change cost (fromOldNumber b.atSource q C next) = _
      rw [oldNumber (done := next) (n := p.move+lineNodes b.toTarget+n) ok b.atSource C further]
      omega

theorem programCost (ν : Names) (L : Layout) (t : NumTm) (yes : ready L t)
    {q : Tester} {p : Profile} (ok : Fits q p) (C : Br) {done : Finish} {n : Nat}
    (h : Fixed done n) :
    cost (program ν L t q C done) = authored ν L t p+n := by
  induction t generalizing q p C done n with
  | var i => exact varCost ν L i (yes i (by simp [StockScopedNumber.uses])) ok C h
  | zero =>
    exact ok.start C done n h
  | succ a ih =>
    have got : ready L a := yes
    have further : Fixed (fun D => q.step (num ν a) D done) (p.step+n) :=
      fun D => ok.step _ D done n h
    have out := ih got ok C further
    change _ = authored ν L a p+(p.step+n) at out
    simp only [program,authored]
    rw [out]
    omega
  | add a b il ir =>
    have A : ready L a := fun i h => yes i (by simp [StockScopedNumber.uses,h])
    have B : ready L b := fun i h => yes i (by simp [StockScopedNumber.uses,h])
    have old : ∀ D next z, Fixed next z → cost (program ν L a q D next) = authored ν L a p+z :=
      fun D next z e => il A ok D e
    simp only [program,authored]
    exact ir B (checkShift ok (num ν a) old) C h
  | mul a b il ir =>
    have A : ready L a := fun i h => yes i (by simp [StockScopedNumber.uses,h])
    have B : ready L b := fun i h => yes i (by simp [StockScopedNumber.uses,h])
    have old : ∀ (qq : Tester) (pp : Profile), Fits qq pp → ∀ D next z, Fixed next z →
        cost (program ν L a qq D next) = authored ν L a pp+z :=
      fun qq pp e D next z h => il A e D h
    simp only [program,authored]
    exact ir B (checkScale ok (num ν a) old) C h

end StockNumberProfileAuthored
