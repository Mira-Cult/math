import StockLiteralBitBound

/-! Syntactic names-only shift for the PA payload quote. Arbitrary old
roof formulas are not copied into the generated material. Fresh binders
require the accurate bound relation, not literal equality of ambient roofs. -/
namespace StockScopeFieldShift
open Z3Source RichGentzen RichGentzen.Signed StockQuoteSyntaxSizes StockReceiptFieldBound

def shift (n : Nat) : E → E
  | .p s j => .p s (n+j)
  | .slot j => .slot j
  | .zero => .zero
  | .bot => .bot
  | .succ a => .succ (shift n a)
  | .neg a => .neg (shift n a)
  | .all s a => .all s (shift n a)
  | .abs s a => .abs s (shift n a)
  | .add a b => .add (shift n a) (shift n b)
  | .mul a b => .mul (shift n a) (shift n b)
  | .eq a b => .eq (shift n a) (shift n b)
  | .ap a b => .ap (shift n a) (shift n b)
  | .conj a b => .conj (shift n a) (shift n b)

theorem size (n : Nat) (a : E) : units (shift n a) = units a := by
  induction a <;> simp_all only [shift,units]

theorem fieldsUpper (n : Nat) (a : E) : highest (shift n a) ≤ n+highest a := by
  induction a <;> simp only [shift,highest] at * <;> omega

theorem scopes (n : Nat) (a : E) : (shift n a).roof = if a.roof = 0 then 0 else n+a.roof := by
  induction a with
  | p s j => simp [shift,E.roof,Nat.add_assoc]
  | slot j | zero | bot => simp [shift,E.roof]
  | succ a ih | neg a ih | abs s a ih | all s a ih => exact ih
  | add a b il ir | mul a b il ir | eq a b il ir | ap a b il ir | conj a b il ir =>
    simp only [shift,E.roof,il,ir]
    by_cases al : a.roof = 0 <;> by_cases be : b.roof = 0 <;>
      simp [al,be] <;> omega

theorem plug (n : Nat) (a w : E) (d : Nat) :
    shift n (E.plug w d a) = E.plug (shift n w) d (shift n a) := by
  induction a generalizing d <;> simp_all only [shift,E.plug]
  split <;> rfl

theorem up (n : Nat) (a : E) (d : Nat) :
    shift n (E.up d a) = E.up d (shift n a) := by
  induction a generalizing d <;> simp_all only [shift,E.up]
  split <;> rfl

theorem close (n : Nat) (a : E) (ρ : Nat → E) (d : Nat) :
    shift n (E.close ρ d a) = E.close (shift n ∘ ρ) d (shift n a) := by
  induction a generalizing d <;> simp_all only [shift,E.close]
  split <;> rfl

def Aligned (n : Nat) (C D : Br) : Prop := bound C = n+bound D

theorem alignPos {n : Nat} {C D : Br} (h : Aligned n C D) (a : E) :
    Aligned n (pos (shift n a)::C) (pos a::D) := by
  unfold Aligned at *
  simp only [bound,scopes,h]
  split <;> omega

theorem alignNeg {n : Nat} {C D : Br} (h : Aligned n C D) (a : E) :
    Aligned n (neg (shift n a)::C) (neg a::D) := by
  unfold Aligned at *
  simp only [bound,scopes,h]
  split <;> omega

theorem base (C : Br) : Aligned (bound C) C [] := by simp [Aligned,bound]

theorem freshMatch {n : Nat} {C D : Br} (h : Aligned n C D) (s : Nat) :
    E.p s (bound C) = shift n (.p s (bound D)) := by
  simp only [shift,Aligned] at *
  rw [h]

#print axioms size
#print axioms fieldsUpper
#print axioms plug
#print axioms scopes
#print axioms alignPos
#print axioms freshMatch
end StockScopeFieldShift
