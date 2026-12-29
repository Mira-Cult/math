import Init

set_option autoImplicit false

namespace TypedPartialObservation

universe u v w

abbrev Valuation {K : Type u} (B : K → Type v) := (q : K) → Option (B q)
abbrev Entry {K : Type u} (B : K → Type v) := (q : K) × B q

/-- Finite observable computations with typed dependent material ports.
No default expression or provider is part of this language. -/
inductive Script {K : Type u} (B : K → Type v) (A : Type w) where
  | ret : A → Script B A
  | ask (q : K) : (B q → Script B A) → Script B A

inductive Outcome {K : Type u} (B : K → Type v) (A : Type w) where
  | complete : A → Outcome B A
  | pending (q : K) : (B q → Script B A) → Outcome B A

structure Report {K : Type u} (B : K → Type v) (A : Type w) where
  support : List (Entry B)
  out : Outcome B A

def push {K : Type u} {B : K → Type v} {A : Type w}
    (r : Entry B) (t : Report B A) : Report B A :=
  ⟨r :: t.support,t.out⟩

def run {K : Type u} {B : K → Type v} {A : Type w}
    (values : Valuation B) : Script B A → Report B A
  | .ret a => ⟨[],.complete a⟩
  | .ask q k =>
    match values q with
    | none => ⟨[],.pending q k⟩
    | some b => push ⟨q,b⟩ (run values (k b))

def agrees {K : Type u} {B : K → Type v}
    (new : Valuation B) (xs : List (Entry B)) : Prop :=
  ∀ h ∈ xs, new h.1 = some h.2

def Extends {K : Type u} {B : K → Type v} (new old : Valuation B) : Prop :=
  ∀ q x, old q = some x → new q = some x

/-- Reuse all completed selections; inspect only the unresolved port. -/
def resume {K : Type u} {B : K → Type v} {A : Type w}
    (fresh : Valuation B) (old : Report B A) : Report B A :=
  match old.out with
  | .complete _ => old
  | .pending q k =>
    match fresh q with
    | none => old
    | some b => let next := run fresh (k b)
      ⟨old.support ++ (⟨q,b⟩ :: next.support),next.out⟩

theorem resumePush {K : Type u} {B : K → Type v} {A : Type w}
    (new : Valuation B) (p : Entry B) (t : Report B A) :
    resume new (push p t) = push p (resume new t) := by
  rcases t with ⟨seen,y⟩
  cases y with
  | complete a => rfl
  | pending k w => cases h : new k <;> simp [resume, push, h]

theorem recorded {K : Type u} {B : K → Type v} {A : Type w}
    (v : Valuation B) (m : Script B A) : agrees v (run v m).support := by
  induction m with
  | ret _ => simp [agrees,run]
  | ask q k ih =>
    cases e : v q with
    | none => simp [agrees,run,e]
    | some b =>
      intro h member
      change h ∈ (run v (.ask q k)).support at member
      simp only [run,e,push,List.mem_cons] at member
      rcases member with first | later
      · subst h; exact e
      · exact ih b h later

theorem exactLocality {K : Type u} {B : K → Type v} {A : Type w}
    (old new : Valuation B) (m : Script B A)
    (supports : agrees new (run old m).support) :
    run new m = resume new (run old m) := by
  induction m with
  | ret _ => rfl
  | ask q k ih =>
    cases prior : old q with
    | none => cases current : new q <;> simp [run,resume,push,prior,current]
    | some selected =>
      have current := supports ⟨q,selected⟩ (by simp [run,prior,push])
      have later : agrees new (run old (k selected)).support := by
        intro entry read
        exact supports entry (by simp [run,prior,push,read])
      simp only [run,prior,current]
      rw [ih selected later,resumePush]

theorem extensionLocality {K : Type u} {B : K → Type v} {A : Type w}
    (old new : Valuation B) (m : Script B A) (extension : Extends new old) :
    run new m = resume new (run old m) :=
  exactLocality old new m (fun a h => extension a.1 a.2 (recorded old m a h))

theorem completedStable {K : Type u} {B : K → Type v} {A : Type w}
    (old new : Valuation B) (m : Script B A)
    (supports : agrees new (run old m).support) {x : A}
    (finished : (run old m).out = .complete x) :
    run new m = run old m := by
  simpa [resume,finished] using exactLocality old new m supports

theorem firstMissing {K : Type u} {B : K → Type v} {A : Type w}
    (old : Valuation B) (m : Script B A) {q : K} {k : B q → Script B A}
    (s : (run old m).out = .pending q k) : old q = none := by
  induction m with
  | ret _ => cases s
  | ask h t ih =>
    cases oldAt : old h with
    | none =>
      simp only [run,oldAt] at s
      cases s
      exact oldAt
    | some x =>
      simp only [run,oldAt,push] at s
      exact ih x s

theorem pendingStable {K : Type u} {B : K → Type v} {A : Type w}
    (old new : Valuation B) (m : Script B A)
    (supports : agrees new (run old m).support) {q : K} {t : B q → Script B A}
    (s : (run old m).out = .pending q t) (absent : new q = none) :
    run new m = run old m := by
  simpa [resume,s,absent] using exactLocality old new m supports

theorem publishedResumes {K : Type u} {B : K → Type v} {A : Type w}
    (old new : Valuation B) (m : Script B A)
    (supports : agrees new (run old m).support) {q : K} {t : B q → Script B A}
    (s : (run old m).out = .pending q t) (x : B q) (authentic : new q = some x) :
    run new m = ⟨(run old m).support ++ (⟨q,x⟩ :: (run new (t x)).support),
      (run new (t x)).out⟩ := by
  simpa [resume,s,authentic] using exactLocality old new m supports

/-- Conditional mathematical completion. It is not a published or
authorized value in any previously missing fiber. -/
def completeWith {K : Type u} {B : K → Type v}
    (p : Valuation B) (default : (q : K) → B q) (q : K) : B q :=
  (p q).getD (default q)

theorem completeAgrees {K : Type u} {B : K → Type v}
    (p : Valuation B) (default : (q : K) → B q) :
    Extends (fun q => some (completeWith p default q)) p := by
  intro q x h
  simp [completeWith,h]


noncomputable def put {K : Type u} {B : K → Type v}
    (old : Valuation B) (q : K) (a : B q) (t : K) : Option (B t) := by
  classical
  exact if eq : q = t then some (eq ▸ a) else old t

@[simp] theorem putHere {K : Type u} {B : K → Type v}
    (v : Valuation B) (q : K) (a : B q) : put v q a q = some a := by
  simp [put]

theorem putOther {K : Type u} {B : K → Type v}
    (v : Valuation B) {q t : K} (a : B q) (diff : q ≠ t) : put v q a t = v t := by
  simp [put,diff]

theorem publishExtends {K : Type u} {B : K → Type v}
    (v : Valuation B) (q : K) (a : B q) (missing : v q = none) : Extends (put v q a) v := by
  intro t x old
  by_cases eq : q = t
  · subst t
    rw [missing] at old
    contradiction
  · exact (putOther v a eq).trans old

#print axioms publishExtends
#print axioms exactLocality
#print axioms extensionLocality
#print axioms firstMissing
#print axioms pendingStable
#print axioms publishedResumes
#print axioms completeAgrees
end TypedPartialObservation
