import GradedClocks.ClosedOpening.Digits
import GradedClocks.ClosedOpening.Projection


namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

/-- Static choice trees are a private strategy on the already defined
board, not the board's admission relation. Each node carries the
corresponding local digit-check receipt. -/
inductive Static (n d : Nat) : Plan → Type
  | pick {q : Plan} (i a : Nat)
      (ok : q.build n d q.pool.length a = some (.pick i)) : Static n d q
  | bind {q r : Plan} (a : Nat)
      (ok : q.build n d q.pool.length a = some (.bind r))
      (p : Static n d r) : Static n d q
  | feed {q r s : Plan} (a : Nat)
      (ok : q.build n d q.pool.length a = some (.feed r s))
      (p : Static n d r) (v : Static n d s) : Static n d q
  | seal {q r : Plan} (a : Nat) (w : Stencil 0)
      (ok : q.build n d q.pool.length a = some (.seal r w))
      (p : Static n d r) : Static n d q
  | replay {q r : Plan} (a : Nat)
      (ok : q.build n d q.pool.length a = some (.replay r))
      (p : Static n d r) : Static n d q

abbrev StaticPlan (n d : Nat) := Sigma (Static n d)
variable {n d : Nat}

def Static.digit {q : Plan} : Static n d q → Nat
  | .pick _ a _ | .bind a _ _ | .feed a _ _ _ | .seal a _ _ _ | .replay a _ _ => a

def Static.action {q : Plan} : Static n d q → Action (StaticPlan n d) (Stencil 0)
  | .pick i _ _ => .pick i
  | .bind _ _ p => .bind ⟨_,p⟩
  | .feed _ _ p v => .feed ⟨_,p⟩ ⟨_,v⟩
  | .seal _ w _ p => .seal ⟨_,p⟩ w
  | .replay _ _ p => .replay ⟨_,p⟩

def projectStatic (n d : Nat) : Relabel (StaticPlan n d) (Stencil 0) Plan (Stencil 0) :=
  ⟨Sigma.fst,id⟩

theorem Static.checked {q : Plan} (p : Static n d q) :
    q.build n d q.pool.length p.digit = some ((projectStatic n d).move p.action) := by
  cases p <;> assumption

abbrev StaticFrame (n d : Nat) := Op (StaticPlan n d) (Stencil 0)
abbrev StaticCell (n d : Nat) := Box (StaticPlan n d) (Stencil 0)
abbrev StaticState (n d : Nat) := State (StaticPlan n d) (Stencil 0)

/-- The strategy refuses exactly as the real board does if an actual
runtime pool has the wrong length. No pool alignment hypothesis is
silently assumed for projection. -/
def strategyRules {p : Nat} (root : Static n d (Plan.initial p)) :
    Rules (StaticPlan n d) (Stencil 0) :=
  ⟨d,fun _=>⟨_,root⟩,fun q l _=>if q.1.pool.length=l then q.2.action else .pick l,
    fun w _=>Raw.decide w⟩

/-- The digit policy is computed from the currently executing plan and
the genuine query reply. Every other move uses a private canonical digit. -/
def strategyDigit (p reply : Nat) : StaticFrame n d → Nat
  | .launch => p
  | .build s _ => s.2.digit
  | .wire w _ _ => wireCode w
  | .ask _ => reply
  | _ => 0

theorem strategySelect {p : Nat} (root : Static n d (Plan.initial p))
    (q : StaticPlan n d) (l a : Nat) :
    (board n d).select q.1 l q.2.digit =
      (projectStatic n d).move ((strategyRules root).select q l a) := by
  by_cases h : q.1.pool.length=l
  · subst l
    simp only [board,strategyRules,ite_true,q.2.checked,Option.getD]
  · simp [board,strategyRules,h,Plan.buildMismatch h,Relabel.move]

theorem strategyAgreement {p : Nat} (root : Static n d (Plan.initial p))
    (reply : Nat) (op : StaticFrame n d) :
    (projectStatic n d).agrees (strategyRules root) (board n d)
      reply (strategyDigit p reply op) op := by
  cases op with
  | launch => rfl
  | build q l => exact strategySelect root q l.length reply
  | wire w z r =>
    change Raw.decide w = (projectStatic n d).wire (Raw.decide w)
    cases Raw.decide w <;> rfl
  | ask => rfl
  | _ => trivial

theorem strategyLegalDigit (p reply : Nat) (op : StaticFrame n d) :
    legalDigit (strategyDigit p reply op) ((projectStatic n d).frame op)=true := by
  cases op with
  | wire w z r => change decide (wireCode w=wireCode w)=true; simp
  | _ => rfl

/-- Exact projection through actual raw closure, guard, pair, arrow and
stack transitions. This theorem includes every possible reentry and
every numerical reply; it has no evaluation or proof-search premise. -/
theorem strategyStep {p : Nat} (root : Static n d (Plan.initial p))
    (reply : Nat) (x : StaticCell n d) (k : List (StaticFrame n d))
    (op : StaticFrame n d) :
    next n d (strategyDigit p reply op) ((projectStatic n d).state (.run x (op::k))) =
      some ((projectStatic n d).state (step (strategyRules root) x k reply op)) := by
  simp only [Relabel.state,List.map_cons,next,strategyLegalDigit,ite_true]
  exact congrArg some ((projectStatic n d).same rfl op x k (strategyAgreement root reply op)).symm

/-- Run the static private strategy under an arbitrary sequence of
reply digits. All private digits are ignored by the policy except
at genuine queries. -/
def staticNext {p : Nat} (root : Static n d (Plan.initial p)) (reply : Nat) :
    StaticState n d → Option (StaticState n d)
  | .run x (op::k) => some (step (strategyRules root) x k reply op)
  | _ => none

def staticPlay {p : Nat} (root : Static n d (Plan.initial p)) :
    StaticState n d → List Nat → Option (List Nat × StaticState n d)
  | s, [] => some ([],s)
  | .run x (op::k), a::as => do
      let (ds,t) ← staticPlay root (step (strategyRules root) x k a op) as
      some (strategyDigit p a op::ds,t)
  | _,_ => none

/-- All finite static histories give actual accepted board histories
with exactly the projected states, not merely valid code labels. -/
theorem strategyPlay {p : Nat} (root : Static n d (Plan.initial p))
    {s t : StaticState n d} {rs ds : List Nat}
    (h : staticPlay root s rs = some (ds,t)) :
    play n d ((projectStatic n d).state s) ds =
      some ((projectStatic n d).state t) := by
  induction rs generalizing s t ds with
  | nil =>
    simp [staticPlay] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons a as ih =>
    cases s with
    | blocked => contradiction
    | run x ops =>
      cases ops with
      | nil => contradiction
      | cons op k =>
        simp only [staticPlay] at h
        cases e : staticPlay root (step (strategyRules root) x k a op) as with
        | none => simp [e] at h
        | some z =>
          obtain ⟨ds',t'⟩ := z
          simp [e] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [play,strategyStep root a x k op,ih e]

theorem strategyAccepted {p : Nat} (root : Static n d (Plan.initial p))
    {t : StaticState n d} {rs ds : List Nat}
    (h : staticPlay root start rs=some (ds,t)) : legal n d ds=true := by
  have hp := strategyPlay root h
  change play n d start ds = _ at hp
  simp [legal,hp]

#print axioms strategyStep
#print axioms strategyPlay
#print axioms strategyAccepted
end Aperture.Graded.Port


namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

/-- Finite factor syntax with precisely the interface information
needed by the actual closed-opening digit encoder. Its source typing
and semantic simulation are separate from board admission. -/
inductive FactorPlan where
  | pick (i : Nat)
  | bind (p : FactorPlan)
  | feed (operand : Form) (p q : FactorPlan)
  | seal (binder operand : Form) (p : FactorPlan)
  | replay (binder : Form) (p : FactorPlan)
  deriving Repr

def FactorPlan.height : FactorPlan → Nat
  | .pick _ => 0
  | .bind p | .seal _ _ p | .replay _ p => p.height+1
  | .feed _ p q => max p.height q.height+1

/-- Check the exact current interface and pool declarations and compile
each finite node through the actual board decoder. The result carries
literal receipts of all emitted digits. This is not a search over
proofs or arbitrary digit histories. -/
def FactorPlan.compile (n d : Nat) (q : Plan) :
    FactorPlan → Option (Static n d q)
  | .pick i =>
    let a:=Plan.pickDigit q i
    match h : q.build n d q.pool.length a with
    | some (.pick j) => if he : j=i then some (.pick i a (he ▸ h)) else none
    | _ => none
  | .bind p =>
    match h : q.build n d q.pool.length Plan.bindDigit with
    | some (.bind r) => (p.compile n d r).map (.bind Plan.bindDigit h)
    | _ => none
  | .feed operand p v =>
    let a:=Plan.feedDigit d operand
    match h : q.build n d q.pool.length a with
    | some (.feed r s) => do
        let u ← p.compile n d r
        let w ← v.compile n d s
        some (.feed a h u w)
    | _ => none
  | .seal f operand p =>
    let a:=Plan.sealDigit d f operand
    match h : q.build n d q.pool.length a with
    | some (.seal r w) => (p.compile n d r).map (.seal a w h)
    | _ => none
  | .replay f p =>
    let a:=Plan.replayDigit d f
    match h : q.build n d q.pool.length a with
    | some (.replay r) => (p.compile n d r).map (.replay a h)
    | _ => none

def FactorPlan.launch (n d : Nat) (t : FactorPlan) :
    Option (Static n d (Plan.initial t.height)) :=
  t.compile n d (Plan.initial t.height)

/-- A local typed-plan derivation makes all intended digit selections
and their descendants available at fixed n,d. -/
inductive FactorPlan.Valid (n d : Nat) : Plan → FactorPlan → Prop
  | pick {q : Plan} {i : Nat} :
      q.build n d q.pool.length (Plan.pickDigit q i)=some (.pick i) →
      Valid n d q (.pick i)
  | bind {q r : Plan} {p : FactorPlan} :
      q.build n d q.pool.length Plan.bindDigit=some (.bind r) →
      Valid n d r p → Valid n d q (.bind p)
  | feed {q r s : Plan} {a : Form} {p v : FactorPlan} :
      q.build n d q.pool.length (Plan.feedDigit d a)=some (.feed r s) →
      Valid n d r p → Valid n d s v → Valid n d q (.feed a p v)
  | seal {q r : Plan} {f a : Form} {w : Stencil 0} {p : FactorPlan} :
      q.build n d q.pool.length (Plan.sealDigit d f a)=some (.seal r w) →
      Valid n d r p → Valid n d q (.seal f a p)
  | replay {q r : Plan} {f : Form} {p : FactorPlan} :
      q.build n d q.pool.length (Plan.replayDigit d f)=some (.replay r) →
      Valid n d r p → Valid n d q (.replay f p)

theorem FactorPlan.compileComplete {n d : Nat} {q : Plan} {t : FactorPlan}
    (h : t.Valid n d q) : ∃ p, t.compile n d q=some p := by
  induction h with
  | pick he =>
    simp only [FactorPlan.compile]
    split <;> simp_all
    all_goals try (obtain ⟨h₁,h₂⟩ := he; subst_vars; simp_all)
    all_goals subst_vars <;> simp_all
  | bind he _ ih =>
    obtain ⟨p,hp⟩ := ih
    simp only [FactorPlan.compile]
    split <;> simp_all
    all_goals try (obtain ⟨h₁,h₂⟩ := he; subst_vars; simp_all)
    all_goals subst_vars <;> simp_all
  | feed he _ _ ihp ihv =>
    obtain ⟨p,hp⟩ := ihp
    obtain ⟨v,hv⟩ := ihv
    simp only [FactorPlan.compile]
    split <;> simp_all
    all_goals try (obtain ⟨h₁,h₂⟩ := he; subst_vars; simp_all)
    all_goals subst_vars <;> simp_all
  | «seal» he _ ih =>
    obtain ⟨p,hp⟩ := ih
    simp only [FactorPlan.compile]
    split <;> simp_all
    all_goals try (obtain ⟨h₁,h₂⟩ := he; subst_vars; simp_all)
    all_goals subst_vars <;> simp_all
  | replay he _ ih =>
    obtain ⟨p,hp⟩ := ih
    simp only [FactorPlan.compile]
    split <;> simp_all
    all_goals try (obtain ⟨h₁,h₂⟩ := he; subst_vars; simp_all)
    all_goals subst_vars <;> simp_all

/-- Every accepted emitted script is a private strategy on the same
clock: each of its finite executions can be replayed using the
exact numeric digit sequence. -/
theorem FactorPlan.compileReplay {n d : Nat} {t : FactorPlan}
    {root : Static n d (Plan.initial t.height)}
    (_h : t.launch n d=some root)
    {rs ds : List Nat} {s : StaticState n d}
    (h : staticPlay root start rs=some (ds,s)) :
    play n d start ds=some ((projectStatic n d).state s) :=
  strategyPlay root h

#print axioms FactorPlan.compileComplete
#print axioms FactorPlan.compileReplay
end Aperture.Graded.Port
