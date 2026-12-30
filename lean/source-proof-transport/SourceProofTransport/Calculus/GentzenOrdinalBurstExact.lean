import SourceProofTransport.Calculus.GentzenOrdinalStableBurst

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)

def quietMarks (n : Nat) : List Mark := List.replicate n .tick

theorem quietMarks_glue (m n : Nat) : quietMarks (m+n) = quietMarks m ++ quietMarks n := by
  induction m with
  | zero => simp [quietMarks]
  | succ m ih => simp [quietMarks,Nat.succ_add,List.replicate_succ] at *

theorem quietStepTape (ρ : Env) (z : Data) (i : Nat) (g : Stream) :
    (quietStep ρ z i).plan.trace g = [.tick,.tick] := rfl

theorem quietRunTape (ρ : Env) (z : Data) (m : Nat) (g : Stream) :
    (quietRun ρ z m).plan.trace g = quietMarks (1+6*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [quietRun,Online.iterate,Online.combine,Plan.trace,Plan.trace_bind]
    change .tick :: ((quietRun ρ z m).plan.trace g ++ [.tick,.tick,.tick,.tick,.tick]) =
      quietMarks (1+6*(m+1))
    rw [ih]
    calc
      Mark.tick :: (quietMarks (1+6*m) ++ [.tick,.tick,.tick,.tick,.tick]) =
        quietMarks 1 ++ (quietMarks (1+6*m) ++ quietMarks 5) := rfl
      _ = quietMarks (1+((1+6*m)+5)) := by rw [← quietMarks_glue, ← quietMarks_glue]
      _ = quietMarks (1+6*(m+1)) := by congr 1; omega

/-- Exact outer prefix: the existing source plan exposes address zero
before any reply-selected structural iteration. -/
theorem actualBodyFirst (ρ : Env) (z : ρ 0 = .num 0) (o : ρ 1 = .oracle)
    (g : Stream) :
    ((actualBody z o).plan.trace g).take 5 = [.tick,.tick,.tick,.tick,.read 0 (g 0)] := by
  simp only [actualBody,Online.bindE,Online.combine,Online.value,Clocked.value,Clocked.forgetDepth,
    Plan.trace,Plan.trace_bind,Plan.result,readCall,Online.read,Clocked.read]
  rfl

def numberedAdvance {ρ : Env} (o : ρ 1 = .oracle) (z x : Data) (i : Nat) (px : Same z x) :
    Online (.advance (.clos (.lam eachBody) ρ) i x) (Same z) :=
  (numberedStep o z i).combine (fun _ h => h x px) Actual.advance

def requiredBlock (g : Stream) (i : Nat) : List Mark :=
  quietMarks 8 ++ [.read (i+1) (g (i+1))] ++ quietMarks (4+6*g (i+1))

theorem numberedAdvanceTape {ρ : Env} (o : ρ 1 = .oracle) (z x : Data)
    (i : Nat) (px : Same z x) (g : Stream) :
    (numberedAdvance o z x i px).plan.trace g = requiredBlock g i := by
  simp only [numberedAdvance,numberedStep,twice,Clocked.betaValue,Clocked.forgetDepth,Online.combine,
    Online.value,Clocked.value,Online.parent,Online.bindE,Online.pass,readCall,Online.read,Clocked.read,
    Plan.trace,Plan.trace_bind,Plan.result,Online.reindex]
  rw [quietRunTape]
  have e : 4+6*g (i+1) = 3+(1+6*g (i+1)) := by omega
  rw [requiredBlock,e,quietMarks_glue 3]
  simp only [List.append_nil]
  rfl

def numberedRun {ρ : Env} (o : ρ 1 = .oracle) (z x : Data) (px : Same z x) (n : Nat) :
    Online (.iter x (.clos (.lam eachBody) ρ) n) (Same z) :=
  Online.iterate px (numberedStep o z) n

def blocks (g : Stream) : Nat → List Mark
  | 0 => []
  | n+1 => blocks g n ++ requiredBlock g n

theorem numberedRunTape {ρ : Env} (o : ρ 1 = .oracle) (z x : Data) (px : Same z x)
    (n : Nat) (g : Stream) :
    (numberedRun o z x px n).plan.trace g = quietMarks (n+1) ++ blocks g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let returned := (numberedRun o z x px n).plan.result g
    simp only [numberedRun, Online.iterate, Online.combine, Plan.trace, Plan.trace_bind]
    change Mark.tick ::
      (((numberedRun o z x px n).plan.trace g) ++
        (numberedAdvance o z returned.1 n returned.2).plan.trace g) =
      quietMarks (n+1+1) ++ blocks g (n+1)
    rw [ih,numberedAdvanceTape]
    simp only [blocks,List.append_assoc]
    rfl

theorem actualBodyTape (ρ : Env) (z : ρ 0 = .num 0) (o : ρ 1 = .oracle)
    (g : Stream) :
    (actualBody z o).plan.trace g =
      quietMarks 4 ++ [.read 0 (g 0)] ++ quietMarks (g 0+2) ++ blocks g (g 0) := by
  simp only [actualBody,Online.bindE,Online.combine,Online.value,Clocked.value,Clocked.forgetDepth,
    Plan.trace,Plan.trace_bind,Plan.result,readCall,Online.read,Clocked.read,Online.parent]
  change .tick :: ([.tick] ++ .tick :: ([.tick,.read 0 (g 0)] ++
      .tick :: (numberedRun o (.num 0) (ρ 0) ⟨z⟩ (g 0)).plan.trace g)) = _
  rw [numberedRunTape]
  rfl

theorem fullStableTape (g : Stream) :
    StableBurst.actualProgram.plan.trace g =
      quietMarks 30 ++ [.read 0 (g 0)] ++ quietMarks (g 0+2) ++ blocks g (g 0) := by
  change quietMarks 26 ++
    ((actualBody (ρ:=extend (.num 0) Aperture.Pure.Oracle.initial) rfl rfl).plan.trace g) = _
  have e := congrArg (fun tail => quietMarks 26 ++ tail)
    (actualBodyTape (extend (.num 0) Aperture.Pure.Oracle.initial) rfl rfl g)
  exact e

#print axioms fullStableTape
#print axioms actualBodyTape
#print axioms numberedAdvanceTape
#print axioms quietRunTape
#print axioms actualBodyFirst
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
