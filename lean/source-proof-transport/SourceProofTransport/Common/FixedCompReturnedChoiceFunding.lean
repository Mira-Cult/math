import SourceProofTransport.Common.FixedCompReturnedChoiceTrace
import SourceProofTransport.Common.FixedInductionCapturedCompCustody

namespace Aperture.Tier.FixedCompReturnedChoice
open Z3Source
open Aperture.Pure.Oracle (E Data Eval Run initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source.Comprehension
open Aperture.Gentzen.FiniteSponsor
open Aperture.Descent (Stream)

def sourceFrame := (Source.Frame.start 2).push (Source.dual A)
def leftProof : Source.Proof c [] [A] := Source.orR1 baseFm (Source.equalN c .zero)
def rightProof : Source.Proof c [] [A] := Source.orR2 baseFm (Source.equalN c .zero)

theorem literal_sources :
    leftProof.term sourceFrame .nil (.add 0 rfl .nil) =
      .bind (.lam (.bind injectLeft (.call 2 0))) (.bind Source.yes (.call 1 0)) ∧
    rightProof.term sourceFrame .nil (.add 0 rfl .nil) =
      .bind (.lam (.bind injectRight (.call 2 0))) (.bind Source.yes (.call 1 0)) := ⟨rfl,rfl⟩

open Aperture.Tier.FixedInductionCapturedComp.Sponsor (select)

def readSite : List Nat := [0,0,0,0,1,1,1,1,1,1,1,0]
def packSite : List Nat := [1,0,0]
def handlerSite : List Nat := [0,0,0,0,1,1,1,1,1,1,1,1,1,0]

theorem selected_source_paths :
    select program readSite = some (.call 9 0) ∧
    select program packSite = some packBody ∧
    select program handlerSite = some handler := ⟨rfl,rfl,rfl⟩

abbrev w (n : Nat) := picked n

theorem selected_branch (n : Nat) :
    Eval (.run observeChoice (observed n (w n))) (.leaf (.num (result n))) := by
  cases n with
  | zero => exact observed_left _
  | succ n => exact observed_right _

/-- One quote unit per listed source role only.
Ordinary E binds/betas and material rendering are not part of this quote. -/
inductive Role
  | ind (index : Nat)
  | openPkg | stGiven | gdGiven | certGiven
  | cert | outPort | inCall | outCall | observer | result
  deriving DecidableEq, Repr

def compQuote : Nat := 10

def compRole : Nat → Role
  | 0 => .openPkg
  | 1 => .stGiven
  | 2 => .gdGiven
  | 3 => .certGiven
  | 4 => .cert
  | 5 => .outPort
  | 6 => .inCall
  | 7 => .outCall
  | 8 => .observer
  | _ => .result

def roleAt (n p : Nat) : Role := if p < n then .ind p else compRole (p-n)

def quote (n : Nat) : Nat := n + compQuote
def prelaunch : Counts 2 := twoLevel 1 0

def Actual (n : Nat) : Role → Prop
  | .ind i => i < n ∧ Eval (.advance stepData i (picked i)) (.leaf right)
  | .openPkg => Eval (.invoke pkg (cb n (w n))) (.leaf (.num (result n)))
  | .stGiven => Eval (.invoke (cb n (w n)) (st n (w n))) (.leaf (partSt n (w n)))
  | .gdGiven => Eval (.invoke (partSt n (w n)) (gd n (w n))) (.leaf (partGd n (w n)))
  | .certGiven => Eval (.invoke (partGd n (w n)) (cert n (w n))) (.leaf (.num (result n)))
  | .cert => Eval (.invoke (cert n (w n)) (.num n)) (.leaf (pair n (w n)))
  | .outPort => Eval (.invoke (pairK n (w n)) (twin n (w n))) (.leaf (outK n (w n)))
  | .inCall => Eval (.run (.call 0 6) (fields n (w n))) (.leaf (w n))
  | .outCall => Eval (.run (.call 2 0) (extend (w n) (fields n (w n)))) (.leaf (w n))
  | .observer => Eval (.run observeChoice (observed n (w n))) (.leaf (.num (result n)))
  | .result => Eval (.run after (reply n)) (.leaf (.num (result n)))

private theorem trueCertificateRecipient (n : Nat) :
    Actual n .certGiven := by
  have after := selected_branch n
  let d := authentic n (w n)
  apply Eval.beta
  unfold point
  have e : Eval (.run (.call 0 4) (pt n (w n))) (.leaf (pair n (w n))) :=
    .call d.certCall
  refine Eval.bind (k:=fun _ => .leaf (.num (result n))) e ?_
  intro x hx
  cases hx
  refine Eval.bind (k:=fun _ => .leaf (.num (result n)))
    (show Eval (.run (.lam (.lam pointBranch)) (extend (pair n (w n)) (pt n (w n))))
      (.leaf (pairK n (w n))) from .lam) ?_
  intro p hp
  cases hp
  apply Eval.call
  apply Eval.beta
  unfold Source.AndIntro.pairBody
  have e : Eval (.run (.call 0 1)
      (extend (pairK n (w n)) (extend (twin n (w n)) (twinsEnv n (w n)))))
        (.leaf (outK n (w n))) := .call d.selectedOut
  refine Eval.bind (k:=fun _ => .leaf (.num (result n))) e ?_
  intro o ho
  cases ho
  apply Eval.call
  apply Eval.beta
  unfold pointBranch
  refine Eval.bind (k:=fun _ => .leaf (.num (result n))) d.inCall ?_
  intro a ha
  cases ha
  refine Eval.bind (k:=fun _ => .leaf (.num (result n))) d.outCall ?_
  intro t ht
  cases ht
  exact after

theorem follows_quoted_role (n p : Nat) (live : p < quote n) :
    Actual n (roleAt n p) := by
  unfold roleAt
  split
  · rename_i prior
    exact ⟨prior,step_real_data p (picked p)⟩
  · rename_i endOfInd
    have h : p - n < 10 := by
      change p < n + 10 at live
      omega
    let d := authentic n (w n)
    have casesAt : p-n = 0 ∨ p-n = 1 ∨ p-n = 2 ∨ p-n = 3 ∨ p-n = 4 ∨ p-n = 5 ∨
        p-n = 6 ∨ p-n = 7 ∨ p-n = 8 ∨ p-n = 9 := by omega
    rcases casesAt with e | e | e | e | e | e | e | e | e | e <;> rw [e]
    · exact actual_package n (w n) d (selected_branch n)
    · exact .beta .lam
    · exact .beta .lam
    · exact trueCertificateRecipient n
    · exact d.certCall
    · exact d.selectedOut
    · exact d.inCall
    · exact d.outCall
    · exact selected_branch n
    · exact after_actual_reply n

structure Incoming (g : Stream) where
  launch : Nat
  trace : Eval (.run program initial) expected

def book (g : Stream) (launch : Nat) : Incoming g := ⟨launch,original⟩

structure Key where
  launch : Nat
  path : List Nat
  address : Nat
  n : Nat
  deriving DecidableEq, Repr

def currentKey {g} (q : Incoming g) : Key := ⟨q.launch,readSite,0,g 0⟩

structure Receipt {g : Stream} (q : Incoming g) (key : Key) : Type where
  same : key = currentKey q
  paidRead : Run g (.run (.call 9 0) eZ) (.num key.n)
  funding : Replacement (twoLevel 0 (quote key.n)) prelaunch

def accept {g} (q : Incoming g) (key : Key) : Option (Receipt q key) :=
  if same : key = currentKey q then
    some ⟨same,by cases same; exact .call (.read (i:=0)),.mark (by decide)⟩
  else none

inductive Desk (g : Stream) where
  | pending (q : Incoming g)
  | received {q : Incoming g} {k : Key} (a : Receipt q k)

def Desk.reply {g} : Desk g → Key → Option (Desk g)
  | .pending w,k => (accept w k).map .received
  | .received _,_ => none

theorem refuses_attempted_rearm {g} {q : Incoming g} {k : Key}
    (a : Receipt q k) (retry : Key) : (Desk.received a).reply retry = none := rfl

theorem total_paid_roles {g} {q : Incoming g} {k : Key} (a : Receipt q k) (p : Nat)
    (hasNext : p < quote k.n) :
    Actual k.n (roleAt k.n p) ∧
    Replacement (twoLevel 0 (quote k.n - (p+1))) (twoLevel 0 (quote k.n - p)) ∧
    Aperture.Bridge.test (coefficientPR 2) (packCounts (twoLevel 0 (quote k.n)))
      (packCounts prelaunch) = 1 :=
  ⟨follows_quoted_role k.n p hasNext,.keep (.mark (by omega)),replacementPR a.funding⟩

theorem exactly_two_outer_branches :
    result 0 = 0 ∧ result 2 = 1 ∧ quote 0 = 10 ∧ quote 2 = 12 := ⟨rfl,rfl,rfl,rfl⟩

#print axioms literal_sources
#print axioms selected_source_paths
#print axioms follows_quoted_role
#print axioms total_paid_roles
end Aperture.Tier.FixedCompReturnedChoice
