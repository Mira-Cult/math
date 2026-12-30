import SourceProofTransport.Common.FixedInductionCapturedCompTrace
import SourceProofTransport.Calculus.GentzenFiniteSponsorPR

namespace Aperture.Tier.FixedInductionCapturedComp.Sponsor
open Aperture.Pure.Oracle (Dialogue E Data Eval Run initial)
open Aperture.Pure (extend)
open Aperture.Gentzen.FiniteSponsor
open Aperture.Descent (Stream)

def span : Nat := 10
def prelaunch : Counts 2 := twoLevel 1 0
def stepSite : List Nat := [0,0,0,0,1,1,0]
def querySite : List Nat := [0,0,0,0,1,1,1,1,1,0]
def packageSite : List Nat := [1,0,0]

def select : E → List Nat → Option E
  | q,[] => some q
  | .lam q,0::xs => select q xs
  | .bind q _,0::xs => select q xs
  | .bind _ k,1::xs => select k xs
  | _,_ => none

theorem exact_source_sites :
    select originalRun stepSite = some step ∧
    select originalRun (stepSite ++ [0,0,1,0]) = some (.call 6 0) ∧
    select originalRun querySite = some (.call 7 0) ∧
    select originalRun packageSite = some compBody := ⟨rfl,rfl,rfl,rfl⟩

inductive Role
  | openPkg | st | gdFirst | gdSecond | gdEq | cert | outPort | inCall | outCall | returned
  deriving DecidableEq, Repr

def which : Nat → Role
  | 0 => .openPkg
  | 1 => .st
  | 2 => .gdFirst
  | 3 => .gdSecond
  | 4 => .gdEq
  | 5 => .cert
  | 6 => .outPort
  | 7 => .inCall
  | 8 => .outCall
  | _ => .returned

def Exact (i : Nat) : Role → Prop
  | .openPkg => Eval (.run (.call 6 0) (extend (pointK i) (stepEnv i))) (.leaf (.num i))
  | .st => Eval (.invoke (heldSt i) (.num i)) (.leaf (stI i))
  | .gdFirst => Eval (.invoke (heldGd i) (.num i)) (.leaf (gdI i))
  | .gdSecond => Eval (.invoke (gdI i) (.num i)) (.leaf (gdII i))
  | .gdEq => Eval (.invoke (gdII i) oldEq) (.leaf (gdProof i))
  | .cert => Eval (.invoke (heldCert i) (.num i)) (.leaf (certPair i))
  | .outPort => Eval (.invoke (pairConsumer i) (twin i)) (.leaf (haveOut i))
  | .inCall => Eval (.run (.call 0 10) (pointBodyEnv i)) (.leaf oldEq)
  | .outCall => Eval (.run (.call 2 0) (extend oldEq (pointBodyEnv i))) (.leaf oldEq)
  | .returned => Eval (.advance heldStep i oldEq) (.leaf oldEq)

theorem relative_to_receipt {i : Nat} (a : StepReceipt i) (r : Role) : Exact i r := by
  cases r
  · exact a.opened
  · exact a.fields.st
  · exact a.fields.gdFirst
  · exact a.fields.gdSecond
  · exact a.fields.gdAtEq
  · exact a.fields.cert
  · exact a.fields.exposeOut
  · exact a.fields.useIn
  · exact a.fields.useOut
  · exact a.advances

structure Pending (g : Stream) where
  launch : Nat
  atQuery : Eval (.run originalRun initial) expected

def book (g : Stream) (launch : Nat) : Pending g := ⟨launch,original⟩

structure QueryKey where
  launch : Nat
  site : List Nat
  address : Nat
  n : Nat
  deriving DecidableEq, Repr

def key {g} (w : Pending g) : QueryKey := ⟨w.launch,querySite,0,g 0⟩

structure Ready (g : Stream) where
  waiting : Pending g
  paid : Nat
  paidLe : paid ≤ span * g 0

def Ready.rest {g} (r : Ready g) : Nat := span * g 0 - r.paid
def Ready.grade {g} (r : Ready g) : Counts 2 := twoLevel 0 r.rest
def Ready.i {g} (r : Ready g) : Nat := r.paid / span
def Ready.role {g} (r : Ready g) : Role := which (r.paid % span)

structure Received {g} (w : Pending g) (m : QueryKey) where
  exactKey : m = key w
  read : Run g (.run (.call 7 0) e5) (.num m.n)
  ready : Ready g
  root : ready.waiting = w
  emptyPrior : ready.paid = 0
  drops : Replacement ready.grade prelaunch

def receive {g} (w : Pending g) (m : QueryKey) : Option (Received w m) :=
  if h : m = key w then
    some ⟨h,by cases h; exact .call (.read (i:=0)),⟨w,0,Nat.zero_le _⟩,rfl,rfl,
      .mark (by decide)⟩
  else none

theorem entered {g} (w : Pending g) :
    (receive w (key w)).isSome = true := by simp [receive]

theorem exact_funding {g} {w : Pending g} {m : QueryKey} (p : Received w m) :
    p.ready.rest = span * m.n ∧
    Aperture.Bridge.test (coefficientPR 2) (packCounts p.ready.grade)
      (packCounts prelaunch) = 1 := by
  have e : m.n = g 0 := congrArg QueryKey.n p.exactKey
  refine ⟨?_,replacementPR p.drops⟩
  simp [Ready.rest,p.emptyPrior,e]

inductive Desk (g : Stream) where
  | waiting (w : Pending g)
  | ready (r : Ready g)

def Desk.reply {g} (d : Desk g) (m : QueryKey) : Option (Desk g) :=
  match d with
  | .waiting w => (receive w m).map (fun a => .ready a.ready)
  | .ready _ => none

theorem no_repeat_reply {g} (r : Ready g) (m : QueryKey) :
    (Desk.ready r).reply m = none := rfl

structure RoleKey where
  launch : Nat
  site : List Nat
  package : List Nat
  generation : Nat
  role : Role
  deriving DecidableEq, Repr

def next {g} (r : Ready g) : RoleKey :=
  ⟨r.waiting.launch,stepSite,packageSite,r.i,r.role⟩

structure Spent {g} (r : Ready g) (m : RoleKey) where
  exact : m = next r
  inRange : r.i < g 0
  actual : StepReceipt r.i
  evidence : Exact m.generation m.role
  after : Ready g
  owner : after.waiting = r.waiting
  increments : after.paid = r.paid + 1
  drops : Replacement after.grade r.grade

def spend {g} (r : Ready g) (m : RoleKey) : Option (Spent r m) :=
  if exact : m = next r then
    if room : r.paid < span * g 0 then
      let p := actualStep r.i
      let r' : Ready g := ⟨r.waiting,r.paid+1,by omega⟩
      some ⟨exact,by
        change r.paid / 10 < g 0
        change r.paid < 10 * g 0 at room
        omega,p,
        by rw [exact]; exact relative_to_receipt p r.role,r',rfl,rfl,
        .keep (.mark (by
          change span * g 0 - (r.paid + 1) < span * g 0 - r.paid
          omega))⟩
    else none
  else none

theorem spends_one {g} {r : Ready g} {m} (v : Spent r m) :
    v.after.rest + 1 = r.rest ∧
    Aperture.Bridge.test (coefficientPR 2) (packCounts v.after.grade)
      (packCounts r.grade) = 1 := by
  refine ⟨?_,replacementPR v.drops⟩
  have h := v.after.paidLe
  rw [v.increments] at h
  simp only [Ready.rest,v.increments]
  omega

theorem wrong_before_spend {g} {r : Ready g} {m} (h : m ≠ next r) :
    spend r m = none := by simp [spend,h]

theorem wrong_generation {g} {r : Ready g} {m} (h : m.generation ≠ r.i) :
    spend r m = none := wrong_before_spend fun eq => h (congrArg RoleKey.generation eq)

theorem wrong_role {g} {r : Ready g} {m} (h : m.role ≠ r.role) :
    spend r m = none := wrong_before_spend fun eq => h (congrArg RoleKey.role eq)

theorem wrong_owner {g} {r : Ready g} {m} (h : m.launch ≠ r.waiting.launch) :
    spend r m = none := wrong_before_spend fun eq => h (congrArg RoleKey.launch eq)

theorem exhausted {g} (r : Ready g) (h : r.rest = 0) (m : RoleKey) :
    spend r m = none := by
  have z : ¬ r.paid < span * g 0 := by unfold Ready.rest at h; omega
  unfold spend
  split <;> simp_all

private theorem whichReturn (j : Nat) (bound : j < span) (h : which j = .returned) :
    j = 9 := by
  change j < 10 at bound
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    omega
  rcases casesJ with e | e | e | e | e | e | e | e | e | e <;> subst j <;>
    simp [which] at h ⊢

theorem returns_only_last {g} {r : Ready g} {m} (p : Spent r m)
    (finish : m.role = .returned) :
    r.paid = span * m.generation + 9 ∧
    Eval (.advance heldStep m.generation oldEq) (.leaf oldEq) := by
  have equality := p.exact
  have ph : which (r.paid % span) = .returned := by rw [equality] at finish; exact finish
  have j := whichReturn _ (Nat.mod_lt _ (by decide)) ph
  have i : m.generation = r.paid / span := congrArg RoleKey.generation equality
  refine ⟨?_,?_⟩
  · rw [i,←j]
    exact (Nat.mod_add_div r.paid span).symm.trans (Nat.add_comm _ _)
  · have e := p.evidence
    rw [finish] at e
    exact e

def atColumn (launch col : Nat) : RoleKey :=
  ⟨launch,stepSite,packageSite,col/span,which (col%span)⟩

def keyRun (launch col : Nat) : Nat → List RoleKey
  | 0 => []
  | n+1 => atColumn launch col :: keyRun launch (col+1) n

def drain {g} : Nat → Ready g → Option (Ready g × List RoleKey)
  | 0,b => some (b,[])
  | n+1,b => do
    let p ← spend b (next b)
    let (last,tail) ← drain n p.after
    return (last,next b :: tail)

theorem has_credit {g} {r : Ready g} (h : 0 < r.rest) :
    (spend r (next r)).isSome = true := by
  have z : r.paid < span * g 0 := by unfold Ready.rest at h; omega
  simp [spend,z]

theorem drains_in_order {g} (n : Nat) (r : Ready g) (enough : r.rest = n) :
    ∃ last, drain n r = some (last,keyRun r.waiting.launch r.paid n) ∧
      last.rest = 0 ∧ last.waiting = r.waiting ∧ last.paid = span * g 0 := by
  induction n generalizing r with
  | zero =>
    have h := r.paidLe
    have z := enough
    unfold Ready.rest at z
    exact ⟨r,rfl,enough,rfl,by omega⟩
  | succ n ih =>
    cases h : spend r (next r) with
    | none =>
      have d := has_credit (r:=r) (by omega)
      simp [h] at d
    | some p =>
      have left := (spends_one p).1
      have e : p.after.rest = n := by omega
      obtain ⟨last,eq,done,owner,tick⟩ := ih p.after e
      refine ⟨last,?_,done,owner.trans p.owner,tick⟩
      simp only [drain,h]
      change ((drain n p.after).bind fun t => some (t.1,next r :: t.2)) = _
      rw [eq,Option.bind_some]
      simp [keyRun,p.owner,p.increments,next,atColumn,Ready.i,Ready.role]

theorem paid_from_actual_reply {g} {w : Pending g} {m} (p : Received w m) :
    ∃ last, drain (span*m.n) p.ready = some (last,keyRun w.launch 0 (span*m.n)) ∧
      last.rest = 0 ∧ last.waiting = w ∧ last.paid = span * g 0 := by
  obtain ⟨last,eq,empty,owner,paid⟩ := drains_in_order _ _ (exact_funding p).1
  exact ⟨last,by simpa [p.root,p.emptyPrior] using eq,empty,owner.trans p.root,paid⟩

/-- Consecutive purchased blocks always contain the same ten static
roles, in order, but they belong to distinct actual Ind generations. -/
theorem exact_column (launch i j : Nat) (localPos : j < span) :
    atColumn launch (span*i+j) = ⟨launch,stepSite,packageSite,i,which j⟩ := by
  change j < 10 at localPos
  have q : (10*i+j)/10 = i := by omega
  have m : (10*i+j)%10 = j := by omega
  simp [atColumn,span,q,m]

#print axioms exact_source_sites
#print axioms relative_to_receipt
#print axioms exact_funding
#print axioms returns_only_last
#print axioms paid_from_actual_reply
#print axioms exact_column

end Aperture.Tier.FixedInductionCapturedComp.Sponsor
