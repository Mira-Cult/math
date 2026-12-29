import SourceProofTransport.Source.StockLegacyNumericQuote
import SourceProofTransport.Source.StockScopedLinkedNumber

/-! A non-evaluating cost algebra for the existing Number tester.
Natural weights count exactly one Tree or Line constructor. No term
values, raw clocks, or proof output are computed by a Profile. -/
namespace StockNumberProfileCore
open Z3Source RichGentzen
open StockPALeavesSymbolicSix
open StockPALeavesSymbolicThree (impT impF)
open StockLegacyNumericQuote (trees lines lineNodes)

def cost (t : Tree) : Nat := trees t+lines t
def Fixed (next : Finish) (n : Nat) : Prop := ∀ C, cost (next C) = n
def bit (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem oneBot : cost .bot = 1 := rfl
@[simp] theorem oneClash (a b : E) : cost (.clash a b) = 1 := rfl
@[simp] theorem oneLine (d : Line) : cost (.clashE d) = 1+lineNodes d := rfl
@[simp] theorem negT (a : E) (t : Tree) : cost (.notT a t) = 1+cost t := by simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem negF (a : E) (t : Tree) : cost (.notF a t) = 1+cost t := by simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem conjT (a b : E) (t : Tree) : cost (.andT a b t) = 1+cost t := by simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem conjF (a b : E) (p q : Tree) : cost (.andF a b p q) = 1+cost p+cost q := by
  simp only [cost,trees,lines]; omega
@[simp] theorem forallT (s : Nat) (a w : E) (t : Tree) : cost (.allT s a w t) = 1+cost t := by
  simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem forallF (s : Nat) (a : E) (n : Nat) (t : Tree) : cost (.fresh s a n t) = 1+cost t := by
  simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem betaT (s : Nat) (a w : E) (t : Tree) : cost (.betaT s a w t) = 1+cost t := by
  simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem betaF (s : Nat) (a w : E) (t : Tree) : cost (.betaF s a w t) = 1+cost t := by
  simp [cost,trees,lines,Nat.add_assoc]
@[simp] theorem arrowT (a b : E) (p q : Tree) : cost (impT a b p q) = 3+cost p+cost q := by
  simp [impT]; omega
@[simp] theorem arrowF (a b : E) (t : Tree) : cost (impF a b t) = 3+cost t := by
  simp [impF]; omega
@[simp] theorem closed (p : Tester) (a : E) : cost (close p a) = 1 := rfl

structure Profile where
  drawn : Bool
  start : Nat
  step : Nat
  move : Nat
  deriving Repr

structure Fits (q : Tester) (p : Profile) : Prop where
  drawn : q.drawn = p.drawn
  start : ∀ C done n, Fixed done n → cost (q.start C done) = p.start+n
  step : ∀ a C done n, Fixed done n → cost (q.step a C done) = p.step+n
  move : ∀ a b d C done n, Fixed done n → cost (q.move a b d C done) = p.move+lineNodes d+n

theorem checkBase (a : E) : Fits (base a) ⟨false,0,5,11⟩ := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro C done n h
    simpa [base] using h C
  · intro x C done n h
    simp [base,stepBase,h _] <;> omega
  · intro x y d C done n h
    simp [base,moveBase,h _] <;> omega

def shiftProfile (p : Profile) (carried : Nat) : Profile :=
  ⟨true,carried+p.move+2,p.step+p.move+2,p.move+2⟩

theorem checkShift {q : Tester} {p : Profile} (ok : Fits q p) (a : E)
    {oldA : Br → Finish → Tree} {carried : Nat}
    (old : ∀ C done n, Fixed done n → cost (oldA C done) = carried+n) :
    Fits (shift q a oldA) (shiftProfile p carried) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro C done n h
    have continuation : Fixed (fun D => q.move a (.add a .zero) (.sym (.addZ a)) D done) (p.move+2+n) := by
      intro D
      exact ok.move a _ _ D done n h
    have exact := old C _ _ continuation
    change _ = carried+(p.move+2+n) at exact
    change _ = carried+p.move+2+n
    dsimp only [shift]
    rw [exact]
    omega
  · intro v C done n h
    have continuation : Fixed (fun D => q.move (.succ (.add a v)) (.add a (.succ v)) (.sym (.addS a v)) D done)
        (p.move+2+n) := by intro D; exact ok.move _ _ _ D done n h
    have exact := ok.step (.add a v) C _ _ continuation
    change _ = p.step+(p.move+2+n) at exact
    change _ = p.step+p.move+2+n
    dsimp only [shift]
    rw [exact]
    omega
  · intro u v d C done n h
    change cost (q.move (.add a u) (.add a v) (.add (.refl a) d) C done) = _
    rw [ok.move _ _ _ _ _ _ h]
    simp [lineNodes,shiftProfile] <;> omega

def scaleProfile (p : Profile) (makeA : Profile → Nat) : Profile :=
  ⟨true,p.start+p.move+2,makeA (shiftProfile p 0)+p.move+2,p.move+2⟩

theorem checkScale {q : Tester} {p : Profile} (ok : Fits q p) (a : E)
    {makeA : Program} {call : Profile → Nat}
    (old : ∀ q p, Fits q p → ∀ C done n, Fixed done n → cost (makeA q C done) = call p+n) :
    Fits (scale q a makeA) (scaleProfile p call) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro C done n h
    have continuation : Fixed (fun D => q.move .zero (.mul a .zero) (.sym (.mulZ a)) D done)
        (p.move+2+n) := by intro D; exact ok.move _ _ _ D done n h
    have exact := ok.start C _ _ continuation
    change _ = p.start+(p.move+2+n) at exact
    change _ = p.start+p.move+2+n
    dsimp only [scale]
    rw [exact]
    omega
  · intro v C done n h
    let carry := E.mul a v
    let sub := shift q carry (fun D k => k D)
    have inferred : Fits sub (shiftProfile p 0) := checkShift ok carry (by
      intro D k l h
      simpa using h D)
    have continuation : Fixed (fun D => q.move (.add carry a) (.mul a (.succ v)) (.sym (.mulS a v)) D done)
      (p.move+2+n) := by intro D; exact ok.move _ _ _ D done n h
    have exact := old sub _ inferred C _ _ continuation
    change _ = call (shiftProfile p 0)+(p.move+2+n) at exact
    change cost (makeA sub C _) = call (shiftProfile p 0)+p.move+2+n
    rw [exact]
    omega
  · intro u v d C done n h
    change cost (q.move (.mul a u) (.mul a v) (.mul (.refl a) d) C done) = _
    rw [ok.move _ _ _ _ _ _ h]
    simp [lineNodes,scaleProfile] <;> omega

end StockNumberProfileCore
