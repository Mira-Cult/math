import GradedClocks.Internal.ApertureFork

/-! Pure fork lower, unpulsed translation. All administrative terms
are produced by syntax recursion. A context K is the body under its hole. -/
namespace Aperture.Pure

inductive S where
  | var (i : Nat)
  | lam (b : S)
  | app (f a : S)
  | draw

def callK (h : T) := T.app (shift h) (.var 0)

def applyK (g k : T) := T.app (.app (shift g) (.var 0)) (.lam (weaken k))

def twice (x : T) := shift (shift x)
def stepper (f : T) := T.lam (.lam (.app (.app (twice f) (.var 0)) (.var 1)))

-- The argument n is the actual numeral delivered by the fork.
def partialNum (n f : T) := T.lam (.lam
  (.app (.app (.app (twice n) (stepper (twice f))) (.lam (callK (.var 0)))) (.var 1)))

def liftNum (n : T) := T.lam (.lam
  (.app (.var 0) (partialNum (twice n) (.var 1))))

def bodyEnv (ρ : Env) := extend (T.var 1) (twice ∘ ρ)

def compile : S → Env → T → T
  | .var i, ρ, k => plug k (ρ i)
  | .lam b, ρ, k => plug k (.lam (.lam (compile b (bodyEnv ρ) (callK (.var 0)))))
  | .app f a, ρ, k =>
    compile f ρ (compile a (shift ∘ ρ) (applyK (.var 0) (weaken k)))
  | .draw, _, k => .q (.lam (plug (weaken k) (liftNum (.var 0))))

def argK (a : S) (ρ : Env) (k : T) :=
  compile a (shift ∘ ρ) (applyK (.var 0) (weaken k))

def closure (b : S) (ρ : Env) :=
  T.lam (.lam (compile b (bodyEnv ρ) (callK (.var 0))))

def seed (m : S) := compile m T.var .z

theorem subTwice (σ : Env) (x : T) : sub (up (up σ)) (twice x) = twice (sub σ x) := by
  simp only [twice,subShift]

theorem subCall (σ h) : sub (up σ) (callK h) = callK (sub σ h) := by
  rw [callK,sub,subShift]; rfl

theorem subApply (σ g k) : sub (up σ) (applyK g k) =
    applyK (sub σ g) (sub (up σ) k) := by
  simp only [applyK,sub,subShift,subWeaken]
  rfl

theorem subStep (σ f) : sub σ (stepper f) = stepper (sub σ f) := by
  simp only [stepper,sub,subTwice]; rfl

theorem subPartial (σ n f) :
    sub σ (partialNum n f) = partialNum (sub σ n) (sub σ f) := by
  simp only [partialNum,sub,subTwice,subStep,subCall]; rfl

theorem subNum (σ n) : sub σ (liftNum n) = liftNum (sub σ n) := by
  simp only [liftNum,sub,subTwice,subPartial]; rfl

theorem subBody (σ ρ : Env) :
    sub (up (up σ)) ∘ bodyEnv ρ = bodyEnv (sub σ ∘ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ => exact subTwice _ _

theorem subCompile (σ : Env) (m : S) (ρ k) :
    sub σ (compile m ρ k) = compile m (sub σ ∘ ρ) (sub (up σ) k) := by
  induction m generalizing σ ρ k with
  | var => rw [compile,subPlug]; rfl
  | lam b ih =>
    rw [compile,subPlug,sub,sub,ih,subBody,subCall]; rfl
  | app f a ih jh =>
    have e : sub (up σ) ∘ (shift ∘ ρ) = shift ∘ (sub σ ∘ ρ) :=
      funext fun _ => subShift _ _
    rw [compile,ih,jh,e,subApply,subWeaken]; rfl
  | draw =>
    rw [compile,sub,sub,subPlug,subWeaken,subNum]; rfl

theorem plugArg (a ρ k v) :
    plug (argK a ρ k) v = compile a ρ (applyK v k) := by
  have e : sub (extend v T.var) ∘ (shift ∘ ρ) = ρ := funext fun _ => dropShift _ _
  rw [argK,plug,subCompile,e,subApply,dropWeaken]; rfl

theorem plugApply (g k v) : plug (applyK g k) v = .app (.app g v) (.lam k) := by
  unfold applyK plug
  rw [sub,sub,sub,dropWeaken]
  change T.app (.app (plug (shift g) v) v) (.lam k) = _
  rw [dropShift]

theorem plugCall (c v) : plug (callK c) v = .app c v := by
  unfold callK plug
  rw [sub]
  exact congrArg (fun f => T.app f v) (dropShift v c)

theorem plugDraw (k v) :
    plug (plug (weaken k) (liftNum (.var 0))) v = plug k (liftNum v) := by
  change sub (extend v T.var) (plug (weaken k) (liftNum (.var 0))) = _
  rw [subPlug,dropWeaken,subNum]; rfl

#print axioms subCompile

def double (a b : T) := extend b (extend a T.var)

theorem doubleBeta {m a b t} (h : Sees (sub (double a b) m) t) :
    Sees (.app (.app (.lam (.lam m)) a) b) t := by
  apply Sees.beta (.left .beta)
  rw [plug,sub]
  apply Sees.beta .beta
  rw [plug,subComp]
  have e : sub (extend b T.var) ∘ up (extend a T.var) = double a b := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact dropShift b (extend a T.var i)
  rw [e]
  exact h

theorem doubleTwice (a b x) : sub (double a b) (twice x) = x := by
  unfold twice shift
  rw [subRen,subRen]
  exact subId _

theorem subBodyArgs (a b ρ) :
    sub (double a b) ∘ bodyEnv ρ = extend a ρ := by
  funext i
  cases i with
  | zero => rfl
  | succ => exact doubleTwice _ _ _

theorem useClosure {b ρ a c t} (h : Sees (compile b (extend a ρ) (callK c)) t) :
    Sees (.app (.app (closure b ρ) a) c) t := by
  apply doubleBeta
  rw [subCompile,subCall,subBodyArgs]
  exact h

theorem useNum {n f c t} (h : Sees (.app c (partialNum n f)) t) :
    Sees (.app (.app (liftNum n) f) c) t := by
  apply doubleBeta
  rw [sub,subPartial,doubleTwice]
  exact h

def chain (n : Nat) (f k : T) := power (stepper f) (.lam k) n

theorem usePartial {n f x c t} (h : Sees (.app (chain n f (callK c)) x) t) :
    Sees (.app (.app (partialNum (church n) f) x) c) t := by
  apply doubleBeta
  simp only [sub,subStep,subCall,doubleTwice]
  exact numeral h

theorem useStep {n f k x t} (h : Sees (.app (.app f x) (chain n f k)) t) :
    Sees (.app (chain (n+1) f k) x) t := by
  apply doubleBeta
  simp only [sub,doubleTwice]
  exact h

#print axioms useClosure
#print axioms usePartial
end Aperture.Pure
