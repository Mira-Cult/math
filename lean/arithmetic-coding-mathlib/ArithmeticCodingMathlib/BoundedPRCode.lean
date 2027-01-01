import Mathlib.Computability.PartrecCode

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.ComputabilityBridge.BoundedProgram
open Nat.Partrec (Code)
open Nat.Partrec.Code

theorem liftBound {c : Code} {b n v k : Nat} (h : evaln b c n = some v) (le : b≤k) :
    evaln k c n = some v := by
  exact Option.mem_def.mp (evaln_mono le (Option.mem_def.mpr h))

/-- A primitive-recursive function has a fixed executable program whose
bounded evaluation is successful at a primitive-recursive numerical bound.
This is stronger than merely knowing some code computes a PR function. -/
theorem boundedCode {f : Nat → Nat} (hf : Nat.Primrec f) :
    ∃ c : Code, ∃ b : Nat → Nat, Primrec b ∧ ∀ n, evaln (b n) c n = some (f n) := by
  induction hf with
  | zero => exact ⟨Code.zero, Nat.succ, Primrec.succ, fun n => by simp [evaln]⟩
  | succ => exact ⟨Code.succ, Nat.succ, Primrec.succ, fun n => by simp [evaln]⟩
  | left => exact ⟨Code.left, Nat.succ, Primrec.succ, fun n => by simp [evaln]⟩
  | right => exact ⟨Code.right, Nat.succ, Primrec.succ, fun n => by simp [evaln]⟩
  | @pair f g hf hg ihf ihg =>
    obtain ⟨cf,bf,bfp,ef⟩ := ihf
    obtain ⟨cg,bg,bgp,eg⟩ := ihg
    refine ⟨Code.pair cf cg, fun n => max (bf n) (max (bg n) n)+1, ?_, ?_⟩
    · exact Primrec.succ.comp (Primrec.nat_max.comp bfp (Primrec.nat_max.comp bgp Primrec.id))
    · intro n
      let k := max (bf n) (max (bg n) n)
      have fn : evaln (k+1) cf n = some (f n) :=
        liftBound (ef n) (by dsimp [k]; omega)
      have gn : evaln (k+1) cg n = some (g n) :=
        liftBound (eg n) (by dsimp [k]; omega)
      change evaln (k+1) (Code.pair cf cg) n = _
      have nk : n≤k := by dsimp [k]; omega
      simp [evaln,nk,fn,gn]
  | @comp f g hf hg ihf ihg =>
    obtain ⟨cf,bf,bfp,ef⟩ := ihf
    obtain ⟨cg,bg,bgp,eg⟩ := ihg
    have gp : Primrec g := Primrec.nat_iff.mpr hg
    refine ⟨Code.comp cf cg, fun n => max (bf (g n)) (max (bg n) n)+1, ?_, ?_⟩
    · exact Primrec.succ.comp (Primrec.nat_max.comp (bfp.comp gp) (Primrec.nat_max.comp bgp Primrec.id))
    · intro n
      let k := max (bf (g n)) (max (bg n) n)
      have fn : evaln (k+1) cf (g n) = some (f (g n)) :=
        liftBound (ef _) (by dsimp [k]; omega)
      have gn : evaln (k+1) cg n = some (g n) :=
        liftBound (eg n) (by dsimp [k]; omega)
      change evaln (k+1) (Code.comp cf cg) n = _
      have nk : n≤k := by dsimp [k]; omega
      simp [evaln,nk,fn,gn]
  | @prec f g hf hg ihf ihg =>
    obtain ⟨cf,bf,bfp,ef⟩ := ihf
    obtain ⟨cg,bg,bgp,eg⟩ := ihg
    have fp : Primrec f := Primrec.nat_iff.mpr hf
    have gp : Primrec g := Primrec.nat_iff.mpr hg
    let H (a : Nat) (j : Nat) : Nat × Nat :=
      j.rec (f a, max (bf a) (Nat.pair a 0)+1)
        fun y ih => (g (Nat.pair a (Nat.pair y ih.1)),
          max (ih.2) (max (bg (Nat.pair a (Nat.pair y ih.1))) (Nat.pair a (y+1)))+1)
    have hp : Primrec₂ H := by
      unfold Primrec₂ H
      let base : Primrec (fun a => (f a,max (bf a) (Nat.pair a 0)+1)) :=
        fp.pair (Primrec.succ.comp (Primrec.nat_max.comp bfp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))))
      let ai : Primrec (Prod.fst : Nat × Nat × (Nat × Nat) → Nat) := Primrec.fst
      let yi : Primrec (fun x : Nat × Nat × (Nat × Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
      let vi : Primrec (fun x : Nat × Nat × (Nat × Nat) => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      let bi : Primrec (fun x : Nat × Nat × (Nat × Nat) => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      let arg := Primrec₂.natPair.comp ai (Primrec₂.natPair.comp yi vi)
      have step := (gp.comp arg).pair (Primrec.succ.comp (Primrec.nat_max.comp bi
        (Primrec.nat_max.comp (bgp.comp arg) (Primrec₂.natPair.comp ai (Primrec.succ.comp yi)))))
      exact Primrec.nat_rec base step.to₂
    have hval (a j : Nat) :
        (H a j).1 = j.rec (f a) (fun y ih => g (Nat.pair a (Nat.pair y ih))) := by
      induction j with
      | zero => rfl
      | succ j ih => simp [H,← ih]
    have he (a j : Nat) :
        evaln (H a j).2 (Code.prec cf cg) (Nat.pair a j) = some (H a j).1 := by
      induction j with
      | zero =>
        let k := max (bf a) (Nat.pair a 0)
        have hn : Nat.pair a 0 ≤ k := Nat.le_max_right _ _
        have e := liftBound (ef a) (k:=k+1) (by dsimp [k]; omega)
        change evaln (k+1) (Code.prec cf cg) (Nat.pair a 0) = _
        simp [evaln,hn,e,H]
      | succ j ih =>
        let arg := Nat.pair a (Nat.pair j (H a j).1)
        let k := max (H a j).2 (max (bg arg) (Nat.pair a (j+1)))
        have hn : Nat.pair a (j+1)≤k := by dsimp [k]; omega
        have old := liftBound ih (k:=k) (by dsimp [k]; omega)
        have new := liftBound (eg arg) (k:=k+1) (by dsimp [k]; omega)
        change evaln (k+1) (Code.prec cf cg) (Nat.pair a (j+1)) = some (g arg)
        simp [evaln,hn,old,new,arg]
    refine ⟨Code.prec cf cg, fun n => (H (Nat.unpair n).1 (Nat.unpair n).2).2, ?_, ?_⟩
    · exact Primrec.snd.comp (hp.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
    · intro n
      have h := he (Nat.unpair n).1 (Nat.unpair n).2
      rw [Nat.pair_unpair,hval] at h
      exact h

#print axioms boundedCode
end Aperture.ComputabilityBridge.BoundedProgram
