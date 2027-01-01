import NativeReaderClock.NormalizedReader
import OrderTraversalShape
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeQuery.NativeReaderClock
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S
open Aperture.Pure (S Config Stack Locals Runs extend start)
open Aperture
abbrev Sh := Shape
abbrev V := Aperture.Pure.Value

/-- Interpret a pure machine draw using the actual native numerical reply,
then silently open that Church numeral once to expose its unthunked body. -/
def rawDraw : Sh := .ask (.lam (.spec (.var 0)))
def decode : S→Sh
  | .var i=>.var i
  | .lam b=>.lam (decode b)
  | .app f x=>.app (decode f) (decode x)
  | .draw=>rawDraw

def iterate (f : Sh) : Nat→Sh→Sh
  | 0,x=>x
  | n+1,x=>iterate f n (.app f x)

theorem iterateSub (f x : Sh) (n : Nat) (σ : Nat→Sh) :
    (iterate f n x).sub σ=iterate (f.sub σ) n (x.sub σ) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp only [iterate,ih,Shape.sub]

theorem iterateRen (f x : Sh) (n : Nat) (r : Nat→Nat) :
    (iterate f n x).ren r=iterate (f.ren r) n (x.ren r) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp only [iterate,ih,Shape.ren]

theorem iterateEnd (f x : Sh) (n : Nat) : iterate f n (.app f x)=.app f (iterate f n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp only [iterate,ih]

def rawChurch (n : Nat) : Sh := .lam (.lam (iterate (.var 1) n (.var 0)))

theorem nativeNumExact (n : Nat) : num n=.gen (rawChurch n) := by
  have h : ∀ n, shape (NativeLongAsk.iterateBody n)=iterate (.var 1) n (.var 0) := by
    intro n; induction n with
    | zero=>rfl
    | succ n ih=>rw [NativeLongAsk.iterateBody,shape,ih,iterate,iterateEnd]; rfl
  simp only [num,NativeLongAsk.numeral,shape,rawChurch,h]

/-- Direct value reification for the actual closure machine. Out of
scope values are represented by unused lambda values, so all stored
argument contexts remain genuine selected value contexts. They never
arise at a closed typed root. -/
def readValue : V→Sh
  | .free i=>.lam (.var (i+1))
  | .clos m ρ=>.lam ((decode m).sub (Shape.upSub (fun i=>readValue (ρ i))))
  | .num n=>rawChurch n
  | .iter n f=>.lam (iterate ((readValue f).ren (·+1)) n (.var 0))

theorem readValueIsValue (v : V) : Value (readValue v) := by cases v <;> exact .lam _

def readEnv (ρ : Locals) : Nat→Sh := fun i=>readValue (ρ i)
def readTerm (m : S) (ρ : Locals) : Sh := (decode m).sub (readEnv ρ)

def readStack : Stack→Sh→Sh
  | .done,t=>t
  | .arg a ρ k,t=>readStack k (.app t (readTerm a ρ))
  | .fn f k,t=>readStack k (.app (readValue f) t)
  | .more n f k,t=>readStack k (iterate (readValue f) n t)

def readConfig : Config→Sh
  | .eval m ρ k=>readStack k (readTerm m ρ)
  | .ret v k=>readStack k (readValue v)
  | .call f x k=>readStack k (.app (readValue f) (readValue x))

theorem iterateStep {f x y : Sh} {o : Option Nat} (hf : Value f) (h : Step x o y) (n : Nat) :
    Step (iterate f n x) o (iterate f n y) := by
  induction n generalizing x y with
  | zero=>exact h
  | succ n ih=>exact ih (.appR hf h)

theorem stackStep (k : Stack) {x y : Sh} {o : Option Nat} (h : Step x o y) :
    Step (readStack k x) o (readStack k y) := by
  induction k generalizing x y with
  | done=>exact h
  | arg a ρ k ih=>exact ih (.appL h)
  | fn f k ih=>exact ih (.appR (readValueIsValue f) h)
  | more n f k ih=>exact ih (iterateStep (readValueIsValue f) h n)

theorem stackSilent (k : Stack) {x y : Sh} (h : Silent x y) :
    Silent (readStack k x) (readStack k y) := by
  induction h with
  | refl=>exact .refl _
  | next e _ ih=>exact .next (stackStep k e) ih

/-- Actual chronological selected dialogue, with pure administrative
steps retained only as proofs, not as extra ordinal observations. -/
inductive Dialogue : Sh→Tree Nat→Prop where
  | leaf {t} : Value t → Dialogue t .leaf
  | silent {t u T} : Step t none u → Dialogue u T → Dialogue t T
  | reply {t : Sh} {f : Nat→Tree Nat} {w : Nat→Sh} : (∀ n,Step t (some n) (w n)) → (∀ n,Dialogue (w n) (f n)) → Dialogue t (.node f)

theorem dialogueSilent {x y : Sh} {T : Tree Nat} (h : Silent x y) (d : Dialogue y T) : Dialogue x T := by
  induction h with
  | refl=>exact d
  | next h _ ih=>exact .silent h (ih d)

/-- Exact pure-machine beta after substituting its captured environment. -/
theorem closureCall {m : S} {ρ : Locals} (x : V) :
    Step (.app (readValue (.clos m ρ)) (readValue x)) none (readTerm m (extend x ρ)) := by
  have h : plug ((decode m).sub (Shape.upSub (readEnv ρ))) (readValue x)=readTerm m (extend x ρ) := by
    rw [betaSub]
    unfold readTerm
    congr
    funext i
    cases i <;> rfl
  exact h ▸ Step.beta (readValueIsValue x)

theorem numeralCall (n : Nat) (f : V) :
    Step (.app (readValue (.num n)) (readValue f)) none (readValue (.iter n f)) := by
  have h : plug (.lam (iterate (.var 1) n (.var 0))) (readValue f)=readValue (.iter n f) := by
    simp [plug,Shape.sub,Shape.upSub,iterateSub,readValue]
  exact h ▸ Step.beta (readValueIsValue f)

theorem iteratorCall (n : Nat) (f x : V) :
    Step (.app (readValue (.iter n f)) (readValue x)) none (iterate (readValue f) n (readValue x)) := by
  have h : plug (iterate ((readValue f).ren (·+1)) n (.var 0)) (readValue x)=iterate (readValue f) n (readValue x) := by
    simp only [plug,iterateSub,Shape.sub]
    congr 1
    exact plugLift _ _
  exact h ▸ Step.beta (readValueIsValue x)

theorem rawDrawSub (σ : Nat→Sh) : rawDraw.sub σ=rawDraw := rfl

theorem drawAfter (n : Nat) :
    Silent (.app (.lam (.spec (.var 0))) (num n)) (rawChurch n) := by
  rw [nativeNumExact]
  exact .next (.beta (.gen _)) (.next (.typeBeta _) (.refl _))

/-- The actual `Pure.Runs` constructors reify to the exact selected
shape dialogue, including each received integer and all numeral
iteration continuations. -/
theorem pureRunsDialogue {c : Config} {T : Tree Nat} (h : Runs c T) : Dialogue (readConfig c) T := by
  induction h with
  | done=>exact .leaf (readValueIsValue _)
  | var _ ih=>exact ih
  | lam _ ih=>exact ih
  | app _ ih=>exact ih
  | draw h ih=>
    apply Dialogue.reply (w:=fun n=>readStack _ (.app (.lam (.spec (.var 0))) (num n)))
    · intro n
      change Step (readStack _ (rawDraw.sub _)) (some n) _
      rw [rawDrawSub]
      exact stackStep _ (.reply n (.lam _))
    · intro n
      exact dialogueSilent (stackSilent _ (drawAfter n)) (ih n)
  | arg _ ih=>exact ih
  | fn _ ih=>exact ih
  | beta _ ih=>exact .silent (stackStep _ (closureCall _)) ih
  | num _ ih=>exact .silent (stackStep _ (numeralCall _ _)) ih
  | iter _ ih=>exact .silent (stackStep _ (iteratorCall _ _ _)) ih
  | endIter _ ih=>exact ih
  | stepIter _ ih=>exact ih

#print axioms pureRunsDialogue
end NativeQuery.NativeReaderClock
