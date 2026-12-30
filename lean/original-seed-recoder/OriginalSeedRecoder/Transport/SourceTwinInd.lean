import OriginalSeedRecoder.Transport.SourceTwin

/-! Both computations inherit only the visible data of a packet. Running
    the two output cursors in one QF matrix proves certificate independence
    of the ghost context, not merely coherence of the printed term. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open JourneyLaw

def twin (L : PR 1) (x p q : M) :=
  Co p q → runJ (engine L) x p = runJ (engine L) x q

def duo (x p q : M) := pairN x (pairN p q)
def duoAt {α : Sort _} (k : M → M → M → α) (w : M) := k (F w) (F (G w)) (G (G w))
theorem duoRead {α : Sort _} (k : M → M → M → α) (x p q : M) :
    duoAt k (duo x p q) = k x p q := by simp only [duoAt,duo,fstPair,sndPair]

def twinTest (L : PR 1) : Test (M:=M) (duoAt (twin L)) := by
  refine Test.imp (Test.eq ⟨image (F (G sym)),?_⟩ ⟨image (G (G sym)),?_⟩)
    (Test.eq ⟨runJ (engine L) (F sym) (F (G sym)),?_⟩
      ⟨runJ (engine L) (F sym) (G (G sym)),?_⟩) <;>
    intro u <;> simp only [runJ,result,omega_quote]

def twins (L : PR 1) (a : Aim) (x p q : M) :=
  let u := call L a Z Z x p
  let v := call L a Z Z x q
  duo (F u) (G (G (G u))) (G (G (G v)))

def bothTracks (L : PR 1) (a : Aim) : Num (M:=M) (duoAt (twins L a)) :=
  ⟨duoAt (twins L a) sym,by
    intro u
    cases a <;> simp only [duoAt,duo,twins,call,stage,firstCall,secondCall,binderCall,restore,runJ,
      Checker.pushM,Checker.depth,Checker.updateM,result,omega_quote]⟩

def BothSub (L : PR 1) (x p q : M) :=
  ∀ a, F (twins L a x p q) <ₚ x → duoAt (twin L) (twins L a x p q)
theorem twinInd (L : PR 1)
    (step : ∀ x p q : M, BothSub L x p q → twin L x p q)
    (x p q : M) : twin L x p q := by
  let test := twinTest (M:=M) L
  let rows := [Aim.neg,.impL,.impR,.andL,.andR,.orL,.orR,.all,.ex]
  let code := fun a => (bothTracks (M:=M) L a).code
  have all : ∀ u : M, at1 test.code u = O := by
    apply treeInduction first _ (rows.map code)
    intro u ih
    obtain ⟨x,p,q,rfl⟩ : ∃ x p q, u = duo x p q :=
      ⟨F u,F (G u),G (G u),by rw [duo,pair_decode,pair_decode]⟩
    rw [test.eval,duoRead]
    apply step
    intro a
    have j := ih (code a) (List.mem_map.mpr ⟨a,by cases a <;> simp [rows],rfl⟩)
    unfold code at j
    rw [(bothTracks L a).eval,duoRead,fE,fE,duo,fstPair,test.eval] at j
    exact j
  have h := (test.eval _).mp (all (duo x p q))
  rw [duoRead] at h
  exact h

#print axioms twinInd
end Relay
end Aperture.PRA.Finite.Expr.Plain
