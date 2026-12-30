import OriginalSeedRecoder.Transport.SourceWireEngine

/-! One numerical induction, with a finite table of requests. Its measure
    is the formula code, not the size of the generated packet. Computing
    the right request can involve the packet returned by the left one. -/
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

def stage (d c x p : M) := pairN x (pairN d (pairN c p))
def splitAt {α : Sort _} (q : M → M → M → M → α) (u : M) :=
  q (F (G u)) (F (G (G u))) (F u) (G (G (G u)))

theorem atStage {α : Sort _} (q : M → M → M → M → α) (d c x p : M) :
    splitAt q (stage d c x p) = q d c x p := by
  simp only [splitAt,stage,fstPair,sndPair]
theorem stageAll (u : M) : ∃ d c x p, u = stage d c x p :=
  ⟨F (G u),F (G (G u)),F u,G (G (G u)),by simp only [stage,pair_decode]⟩

def want (L : PR 1) (d c x p : M) :=
  restore (fun v n f r b z w => Permit v d c n f r b z x w (runJ (engine L) x p)) p
def wantN (L : PR 1) (d c x p : M) :=
  restore (fun v n f r b z w => permitN v d c n f r b z x w (runJ (engine L) x p)) p

def wantTest (L : PR 1) : Test (M:=M) (splitAt (want L)) :=
  ⟨splitAt (wantN L) sym,by
    intro u
    simp only [splitAt,wantN,want,restore,runJ,result,omega_quote,permitIff]⟩

inductive Aim | neg | impL | impR | andL | andR | orL | orR | all | ex

def firstCall (k : Nat) (d c x p : M) :=
  stage d c (F (G x)) (restore (grab k (G x)) p)
def secondCall (L : PR 1) (k : Nat) (d c x p : M) :=
  let l := runJ (engine L) (F (G x)) (restore (grab k (G x)) p)
  stage d c (G (G x)) (restore (hand k (G x) l) p)
def binderCall (k : Nat) (d c x p : M) :=
  stage d (Checker.pushM c (F (G x))) (G (G x)) (restore (grab k (G x)) p)
def call (L : PR 1) (a : Aim) (d c x p : M) :=
  match a with
  | .neg => stage d c (G x) (restore (grab 3 (G x)) p)
  | .impL => firstCall 4 d c x p
  | .impR => secondCall L 4 d c x p
  | .andL => firstCall 5 d c x p
  | .andR => secondCall L 5 d c x p
  | .orL => firstCall 6 d c x p
  | .orR => secondCall L 6 d c x p
  | .all => binderCall 7 d c x p
  | .ex => binderCall 8 d c x p

def table (L : PR 1) (a : Aim) : Num (M:=M) (splitAt (call L a)) :=
  ⟨splitAt (call L a) sym,by
    intro u
    cases a <;> simp only [splitAt,call,stage,firstCall,secondCall,binderCall,restore,runJ,
      Checker.pushM,Checker.depth,Checker.updateM,result,omega_quote]⟩

def Sub (L : PR 1) (d c x p : M) :=
  ∀ a, F (call L a d c x p) <ₚ x → splitAt (want L) (call L a d c x p)
theorem byCursor (L : PR 1)
    (step : ∀ d c x p : M, Sub L d c x p → want L d c x p)
    (d c x p : M) : want L d c x p := by
  let test := wantTest (M:=M) L
  let rows := [Aim.neg,.impL,.impR,.andL,.andR,.orL,.orR,.all,.ex]
  let code := fun a => (table (M:=M) L a).code
  have all : ∀ u : M, at1 test.code u = O := by
    apply treeInduction first _ (rows.map code)
    intro u ih
    obtain ⟨d,c,x,p,rfl⟩ := stageAll u
    rw [test.eval,atStage]
    apply step
    intro a
    have q := ih (code a) (List.mem_map.mpr ⟨a,by cases a <;> simp [rows],rfl⟩)
    unfold code at q
    rw [(table L a).eval,atStage,fE,fE,stage,fstPair,test.eval] at q
    exact q
  have q := (test.eval _).mp (all (stage d c x p))
  rw [atStage] at q
  exact q

#print axioms byCursor
end Relay
end Aperture.PRA.Finite.Expr.Plain
