import GradedClocks.Realization.CPS.Trace
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

theorem subDrop (a x : T) : sub (extend a T.var) (shift x)=x := dropShift a x

def closure (b : S) (ρ : Env) := λ λ (code b (extend v[1] (shift2∘ρ)) v[0])
def universal (b : S) (ρ : Env) := λ (code b (shift∘ρ) v[0])
def argK (a : S) (ρ : Env) (k : T) := λ (code a (shift∘ρ) (λ (v[1] ⊙ v[0] ⊙ shift2 k)))
def callK (f k : T) := λ (shift f ⊙ v[0] ⊙ shift k)
def openK (k : T) := λ (v[0] ⊙ shift k)

theorem doubleTraceUnder {g : Nat→Nat} (m a b : T) (q : Nat) (C : T→T)
    (hC : ∀ {x y : T}, Head x y→Head (C x) (C y)) :
    Trace g (C ((λ λ m) ⊙ a ⊙ b)) q (C (sub (double a b) m)) q := by
  apply Trace.prepend (hC (.left .beta))
  rw [plug,sub]
  apply Trace.prepend (hC .beta)
  rw [plug,subComp]
  have e : sub (extend b T.var) ∘ up (extend a T.var) = double a b := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>exact dropShift b (extend a T.var i)
  rw [e]
  exact .refl _ _

theorem doubleTrace {g : Nat→Nat} (m a b : T) (q : Nat) :
    Trace g ((λ λ m) ⊙ a ⊙ b) q (sub (double a b) m) q :=
  doubleTraceUnder m a b q id (fun e=>e)

theorem closureTrace {g : Nat→Nat} (b : S) (ρ : Env) (a k : T) (q : Nat) :
    Trace g (closure b ρ ⊙ a ⊙ k) q (code b (extend a ρ) k) q := by
  have h := doubleTrace (g:=g) (code b (extend v[1] (shift2∘ρ)) v[0]) a k q
  rw [subCode] at h
  have e : sub (double a k) ∘ extend v[1] (shift2∘ρ) = extend a ρ := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>exact doubleTwice _ _ _
  rw [e] at h
  exact h

theorem universalTrace {g : Nat→Nat} (b : S) (ρ : Env) (k : T) (q : Nat) :
    Trace g (universal b ρ ⊙ k) q (code b ρ k) q := by
  apply Trace.prepend .beta
  rw [plug,subCode]
  have e : sub (extend k T.var)∘(shift∘ρ)=ρ := funext fun i=>dropShift _ _
  rw [e]
  exact .refl _ _

theorem argTrace {g : Nat→Nat} (a : S) (ρ : Env) (k f : T) (q : Nat) :
    Trace g (argK a ρ k ⊙ f) q (code a ρ (callK f k)) q := by
  apply Trace.prepend .beta
  rw [plug,subCode]
  have e : sub (extend f T.var)∘(shift∘ρ)=ρ := funext fun i=>dropShift _ _
  rw [e]
  simp only [sub]
  rw [show sub (up (extend f T.var)) (shift2 k)=shift k by rw [shift2,subShift,subDrop]]
  simp only [up,extend,callK]
  exact .refl _ _

theorem callTrace {g : Nat→Nat} (f a k : T) (q : Nat) :
    Trace g (callK f k ⊙ a) q (f ⊙ a ⊙ k) q := by
  apply Trace.prepend .beta
  simp only [plug,sub,subDrop,extend]
  exact .refl _ _

theorem openTrace {g : Nat→Nat} (f k : T) (q : Nat) :
    Trace g (openK k ⊙ f) q (f ⊙ k) q := by
  apply Trace.prepend .beta
  simp only [plug,sub,subDrop,extend]
  exact .refl _ _

theorem drawTrace (g : Nat→Nat) (k : T) (q : Nat) :
    Trace g (code .draw T.var k) q (k ⊙ numericV (church (g q))) (q+1) := by
  apply Trace.trans (Trace.ask _ _)
  apply Trace.prepend .beta
  simp only [plug,sub,subDrop,subNumericV,extend]
  exact .refl _ _

def stepperC (f : T) := λ λ (shift2 f ⊙ v[0] ⊙ v[1])
def chainC (n : Nat) (f k : T) := power (stepperC f) k n

theorem numericOpenTrace {g : Nat→Nat} (n k : T) (q : Nat) :
    Trace g (numericV n ⊙ k) q (k ⊙ numericF n) q := by
  apply Trace.prepend .beta
  simp only [plug,sub,subNumericF,subDrop,extend]
  exact .refl _ _

theorem numericApplyTrace {g : Nat→Nat} (n f k : T) (q : Nat) :
    Trace g (numericF n ⊙ f ⊙ k) q (k ⊙ numericG n f) q := by
  have h := doubleTrace (g:=g) (v[0] ⊙ numericG (shift2 n) v[1]) f k q
  simp only [sub,subNumericG] at h
  have he : sub (double f k) (shift2 n)=n := doubleTwice _ _ _
  rw [he] at h
  exact h

theorem churchTraceUnder {g : Nat→Nat} (n : Nat) (f k x : T) (q : Nat) :
    Trace g (church n ⊙ f ⊙ k ⊙ x) q (power f k n ⊙ x) q := by
  have h := doubleTraceUnder (g:=g) (power v[1] v[0] n) f k q (fun t=>t ⊙ x) (fun e=>.left e)
  rw [subPower] at h
  exact h

theorem numericIterTrace {g : Nat→Nat} (n : Nat) (f a k : T) (q : Nat) :
    Trace g (numericG (church n) f ⊙ a ⊙ k) q (chainC n f k ⊙ a) q := by
  have h := doubleTrace (g:=g)
    (shift2 (church n) ⊙ (λ λ (shift2 (shift2 f) ⊙ v[0] ⊙ v[1])) ⊙ v[0] ⊙ v[1]) a k q
  have he : sub (double a k) (shift2 (church n))=church n := doubleTwice _ _ _
  simp only [sub,he,subShift2] at h
  rw [show sub (double a k) (shift2 f)=f from doubleTwice _ _ _] at h
  exact h.trans (churchTraceUnder n (stepperC f) k a q)

theorem chainStepTrace {g : Nat→Nat} (n : Nat) (f a k : T) (q : Nat) :
    Trace g (chainC (n+1) f k ⊙ a) q (f ⊙ a ⊙ chainC n f k) q := by
  have h := doubleTrace (g:=g) (shift2 f ⊙ v[0] ⊙ v[1]) (chainC n f k) a q
  simp only [sub] at h
  rw [show sub (double (chainC n f k) a) (shift2 f)=f from doubleTwice _ _ _] at h
  exact h

#print axioms closureTrace
#print axioms argTrace
#print axioms numericIterTrace
#print axioms chainStepTrace
end Aperture.Pure.LazyCPS
