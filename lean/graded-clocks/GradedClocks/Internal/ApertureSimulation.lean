import GradedClocks.Internal.ApertureCPS
namespace Aperture.Pure

/-! Left-to-right closure machine. Variables out of scope remain
rigid, with no application rule. Draws return actual Church values,
whose first application saves the operator and second starts iteration. -/
inductive Value where
  | free (i : Nat)
  | clos (m : S) (ρ : Nat → Value)
  | num (n : Nat)
  | iter (n : Nat) (f : Value)

abbrev Locals := Nat → Value

inductive Stack where
  | done
  | arg (a : S) (ρ : Locals) (k : Stack)
  | fn (g : Value) (k : Stack)
  | more (n : Nat) (f : Value) (k : Stack)

inductive Config where
  | eval (m : S) (ρ : Locals) (k : Stack)
  | ret (v : Value) (k : Stack)
  | call (g a : Value) (k : Stack)

inductive Runs : Config → Tree Nat → Prop where
  | done {v} : Runs (.ret v .done) .leaf
  | var {ρ : Locals} {k i t} : Runs (.ret (ρ i) k) t → Runs (.eval (.var i) ρ k) t
  | lam {ρ k m t} : Runs (.ret (.clos m ρ) k) t → Runs (.eval (.lam m) ρ k) t
  | app {ρ k m a t} : Runs (.eval m ρ (.arg a ρ k)) t → Runs (.eval (.app m a) ρ k) t
  | draw {ρ k f} : (∀ n, Runs (.ret (.num n) k) (f n)) → Runs (.eval .draw ρ k) (.node f)
  | arg {ρ k a g t} : Runs (.eval a ρ (.fn g k)) t → Runs (.ret g (.arg a ρ k)) t
  | fn {k g a t} : Runs (.call g a k) t → Runs (.ret a (.fn g k)) t
  | beta {m ρ a k t} : Runs (.eval m (extend a ρ) k) t → Runs (.call (.clos m ρ) a k) t
  | num {n f k t} : Runs (.ret (.iter n f) k) t → Runs (.call (.num n) f k) t
  | iter {n f x k t} : Runs (.ret x (.more n f k)) t → Runs (.call (.iter n f) x k) t
  | endIter {f v k t} : Runs (.ret v k) t → Runs (.ret v (.more 0 f k)) t
  | stepIter {n f v k t} : Runs (.call f v (.more n f k)) t → Runs (.ret v (.more (n+1) f k)) t

def image : Value → T
  | .free i => .var i
  | .clos m ρ => closure m (fun i => image (ρ i))
  | .num n => liftNum (church n)
  | .iter n f => partialNum (church n) (image f)

def env (ρ : Locals) : Env := image ∘ ρ

theorem envExtend (ρ a) : env (extend a ρ) = extend (image a) (env ρ) := by
  funext i
  cases i <;> rfl

-- The actual term passed as a continuation can be an unevaluated
-- iteration. In particular it need not already be a lambda.
inductive Context : Stack → T → Prop where
  | done : Context .done .z
  | arg {a ρ k b} : Context k b → Context (.arg a ρ k) (argK a (env ρ) b)
  | fn {g k b} : Context k b → Context (.fn g k) (applyK (image g) b)
  | more {n f k b} : Context k b → Context (.more n f k) (callK (chain n (image f) b))
  | resume {k b} : Context k b → Context k (callK (.lam b))

theorem resumeValue {v : T} {k t} (h : ∀ b, Context k b → Sees (plug b v) t)
    (c : T) (hc : Context k (callK c)) : Sees (.app c v) t := by
  rw [← plugCall]
  exact h _ hc

def Sim : Config → Tree Nat → Prop
  | .eval m ρ k, t => ∀ b, Context k b → Sees (compile m (env ρ) b) t
  | .ret v k, t => ∀ b, Context k b → Sees (plug b (image v)) t
  | .call g a k, t => ∀ c, Context k (callK c) → Sees (.app (.app (image g) (image a)) c) t

-- Remove only administrative wrappers. Each non-wrapper case is
-- handled by the corresponding source return frame.
theorem returnCases {k v t}
    (done : k = .done → t = Tree.leaf)
    (arg : ∀ a ρ l, k = .arg a ρ l → Sim (.eval a ρ (.fn v l)) t)
    (fn : ∀ g l, k = .fn g l → Sim (.call g v l) t)
    (endIt : ∀ f l, k = .more 0 f l → Sim (.ret v l) t)
    (stepIt : ∀ n f l, k = .more (n+1) f l → Sim (.call f v (.more n f l)) t) :
    Sim (.ret v k) t := by
  intro b hb
  induction hb with
  | done => rw [done rfl]; exact .stop
  | arg rel _ => rw [plugArg]; exact arg _ _ _ rfl _ (.fn rel)
  | fn rel _ => rw [plugApply]; exact fn _ _ rfl _ (.resume rel)
  | @more n f k b rel _ =>
    rw [plugCall]
    cases n with
    | zero => exact .beta .beta (endIt _ _ rfl _ rel)
    | succ n => exact useStep (stepIt n f k rfl _ (.more rel))
  | resume _ ih =>
    rw [plugCall]
    exact .beta .beta (ih done arg fn endIt stepIt)

theorem simulate {c t} (h : Runs c t) : Sim c t := by
  induction h with
  | done => apply returnCases <;> intros <;> first | rfl | contradiction
  | var _ ih => exact ih
  | lam _ ih =>
    intro b rel
    rw [compile]
    exact ih _ rel
  | app _ ih =>
    intro b rel
    rw [compile]
    exact ih _ (.arg rel)
  | draw _ ih =>
    intro b rel
    rw [compile]
    apply Sees.ask
    intro n
    apply Sees.beta .beta
    rw [plugDraw]
    exact ih n _ rel
  | arg _ ih | fn _ ih | endIter _ ih | stepIter _ ih =>
    apply returnCases <;> intros <;> rename_i e <;> cases e <;> exact ih
  | @beta m ρ a k t _ ih =>
    intro c rel
    rw [image]
    apply useClosure
    change Sees (compile m (extend (image a) (env ρ)) (callK c)) t
    rw [← envExtend]
    exact ih _ rel
  | num _ ih =>
    intro c rel
    rw [image]
    apply useNum
    exact resumeValue ih c rel
  | iter _ ih =>
    intro c rel
    rw [image]
    apply usePartial
    exact resumeValue ih _ (.more rel)

def start (m : S) := Config.eval m Value.free .done

theorem unpulsed {m t} (h : Runs (start m) t) : Sees (seed m) t := by
  have eq : env Value.free = T.var := by funext i; exact image.eq_1 _
  have run := simulate h .z .done
  change Sees (compile m (env Value.free) .z) t at run
  rw [eq] at run
  exact run

#print axioms unpulsed
end Aperture.Pure
