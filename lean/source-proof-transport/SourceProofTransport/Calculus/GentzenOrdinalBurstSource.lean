import SourceProofTransport.Calculus.GentzenOrdinalLimitPlan

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
open Aperture.Pure.Oracle (E Data Job)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Source (fn)
local notation "ℕₜ" => Ty.ground
open Aperture.Tier.Native.Ask (Check)

abbrev Same (z : Data) : Data → Type := fun x => PLift (x = z)
abbrev S := fn ℕₜ (fn ℕₜ ℕₜ)
abbrev O := fn ℕₜ ℕₜ

def keepE : E := .lam (.lam (.ret 0))
def eachBody : E := .bind (.succ 1) (.bind (.call 4 0) (.bind keepE (.recN 3 0 1)))
def eachE : E := .lam (.lam eachBody)
def body : E := .bind eachE (.bind (.call 2 1) (.recN 2 1 0))
def source : E := .bind .zero body

def keepTyped (γ : List Ty) : Check 0 γ keepE S := .lam (.lam (.ret rfl))

def eachTyped : Check 0 [ℕₜ,O] eachE S :=
  .lam (.lam (.bind (.succ rfl) (.bind (.call (a:=ℕₜ) rfl rfl)
    (.bind (keepTyped _) (.recN rfl rfl rfl)))))

def bodyTyped : Check 0 [ℕₜ,O] body ℕₜ :=
  .bind eachTyped (.bind (.call (a:=ℕₜ) rfl rfl) (.recN rfl rfl rfl))

def sourceTyped : Check 0 [O] source ℕₜ := .bind .zero bodyTyped

def twice {j P x} (px : P x) (proof : ∀ g, Actual g j x [.tick,.tick]) :
    Online j P := (Clocked.betaValue px proof).forgetDepth

def readCall {ρ : Env} {s l i : Nat} (os : ρ s = .oracle) (nl : ρ l = .num i) :
    Online (.run (.call s l) ρ) (fun x => {n : Nat // x = .num n}) where
  plan := .tick (Online.read i).plan
  sound g := Actual.call (ρ:=ρ) (i:=s) (j:=l)
    (os.symm ▸ nl.symm ▸ (Online.read i).sound g)

def quietStep (ρ : Env) (z : Data) (i : Nat) :
    Online (.invoke (.clos (.lam (.ret 0)) ρ) (.num i))
      (fun y => Invω (Same z) (Same z) y) := by
  apply twice (proof := fun g => show Actual g
    (.invoke (.clos (.lam (.ret 0)) ρ) (.num i))
    (.clos (.ret 0) (extend (.num i) ρ)) [.tick,.tick] from .beta .lam)
  intro x hx
  exact twice hx (fun _ => .beta .ret)

def quietRun (ρ : Env) (z : Data) (m : Nat) :
    Online (.iter z (.clos (.lam (.ret 0)) ρ) m) (Same z) :=
  .iterate ⟨rfl⟩ (quietStep ρ z) m

def numberedStep {ρ : Env} (oracle : ρ 1 = .oracle) (z : Data) (i : Nat) :
    Online (.invoke (.clos (.lam eachBody) ρ) (.num i))
      (fun x => Invω (Same z) (Same z) x) := by
  apply twice (proof := fun g => show Actual g
    (.invoke (.clos (.lam eachBody) ρ) (.num i))
    (.clos eachBody (extend (.num i) ρ)) [.tick,.tick] from .beta .lam)
  intro x hx
  let xEnv := extend x (extend (.num i) ρ)
  let addressEnv := extend (.num (i+1)) xEnv
  have oldIo : addressEnv 4 = .oracle := oracle
  let addr := Online.value (P := Same (.num (i+1))) ⟨rfl⟩
    (fun _ => show Actual _ (.run (.succ 1) xEnv) (.num (i+1)) [.tick] from .succ rfl)
  have ready : Online (.run (.bind (.call 4 0) (.bind keepE (.recN 3 0 1))) addressEnv) (Same z) :=
    (readCall (ρ:=addressEnv) (s:=4) (l:=0) (i:=i+1) oldIo rfl).bindE (fun a ha => by
      let countEnv := extend (.num ha.1) addressEnv
      let stable : Data := .clos (.lam (.ret 0)) countEnv
      let simple := Online.value (P := Same stable) ⟨rfl⟩
        (fun _ => show Actual _ (.run keepE countEnv) stable [.tick] from .lam)
      have suffix := simple.bindE (fun q hq =>
        (((quietRun countEnv x ha.1).pass (Q:=Same z) (fun _ y => ⟨y.down.trans hx.down⟩)).parent
          (Actual.recN (ρ:=extend stable countEnv) (i:=3) (j:=0) (l:=1) rfl)).reindex
          (congrArg (fun u => Job.run (.recN 3 0 1) (extend u countEnv)) hq.down.symm))
      exact suffix.reindex (congrArg (fun w =>
        Job.run (.bind keepE (.recN 3 0 1)) (extend w addressEnv)) ha.2.symm))
  exact (addr.bindE (fun ad ok => ready.reindex (congrArg (fun w =>
    Job.run (.bind (.call 4 0) (.bind keepE (.recN 3 0 1))) (extend w xEnv)) ok.down.symm))).parent
      (Actual.beta (b:=eachBody) (ρ:=extend (.num i) ρ) (x:=x))

/-- Starting with the actual numeric source witness at old slot0,
address zero is first. Iteration i performs its independently named
address i+1 and executes the actual reply-selected quiet loop. -/
def actualBody {ρ : Env} (zero : ρ 0 = .num 0) (oracle : ρ 1 = .oracle) :
    Online (.run body ρ) (Same (.num 0)) := by
  let st := Online.value (P:=Same (.clos (.lam eachBody) ρ)) ⟨rfl⟩
    (fun _ => show Actual _ (.run eachE ρ) (.clos (.lam eachBody) ρ) [.tick] from .lam)
  exact st.bindE (fun step proof => by
    have fixed : step = .clos (.lam eachBody) ρ := proof.down
    subst step
    let σ := extend (.clos (.lam eachBody) ρ) ρ
    have io : σ 2 = .oracle := oracle
    have zi : σ 1 = .num 0 := zero
    exact (readCall (ρ:=σ) (s:=2) (l:=1) (i:=0) io zi).bindE (fun n actual => by
      have number := actual.2
      let selected := Online.iterate (P:=Same (.num 0)) (z:=ρ 0)
        (h:=.clos (.lam eachBody) ρ) ⟨zero⟩ (numberedStep oracle (.num 0)) actual.1
      exact selected.parent (Actual.recN (ρ:=extend n σ) (i:=2) (j:=1) (l:=0) number)))

def actualSource : Online (.run source Aperture.Pure.Oracle.initial) (Same (.num 0)) :=
  (Online.value (P:=Same (.num 0)) ⟨rfl⟩ (fun _ => .zero)).bindE
    (fun _ proof => proof.down.symm ▸ actualBody rfl rfl)

theorem exact_source_all_replies (g : Stream) :
    Aperture.Pure.Oracle.Run g (.run source Aperture.Pure.Oracle.initial) (.num 0) := by
  have h := (actualSource.sound g).erases
  rw [(actualSource.plan.result g).2.down] at h
  exact h

def chosenAddress : Mark → Option (Nat × Nat)
  | .tick => none
  | .read i n => some (i,n)

def expectedQueries (g : Stream) : Nat → List (Nat × Nat)
  | 0 => []
  | m+1 => expectedQueries g m ++ [(m+1,g (m+1))]

#print axioms sourceTyped
#print axioms numberedStep
#print axioms exact_source_all_replies
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
