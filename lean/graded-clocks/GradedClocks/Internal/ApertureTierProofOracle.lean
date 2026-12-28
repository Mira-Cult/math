import GradedClocks.Internal.ApertureTierAgreement

/-! The only fixed-ceiling ingredients are the consumers of the closed
graph formula. The supplied stock proof can itself specialize at any
grade its finite source context admits. -/
namespace Aperture.Tier.Source.Target
open Z3Source Descent Bridge
open Pure.Oracle (E Run initial Data)
open Aperture.Pure (extend)
open Native.Ask (Check legacy)
open F3 (annotation)

structure Input (n : Nat) where
  code : PR 2
  proof : Pf
  checked : infer (Ctx.empty n) proof = some ⟨[],[Bridge.WO (Formula.formula code)]⟩

def ceiling (n : Nat) := max 1 (n-2)

theorem exactCeiling (n : Nat) (h : 3 ≤ n) : ceiling n = n-2 :=
  Nat.max_eq_right (by omega)

theorem one (n : Nat) : 1 ≤ ceiling n := Nat.le_max_left 1 _

variable {n : Nat} (i : Input n)


def proofTerm := close n i.proof (Analysis.sentence i.code) i.checked

def negative : E := .bind (proofTerm i).term (.lam Analysis.body)

def negativeTyped : Check (ceiling n) [annotation Counter.Op] (negative i)
    (annotation (Positive.PreT i.code)) := by
  have h := weaken (proofTerm i).typed [annotation Counter.Op]
  rw [agreesTy (OpenLK.Model.Shared.target i.code)] at h
  exact .bind h (.lam (legacy (one n) (Analysis.bodyTyped i.code)))

theorem negativeSound (g : Stream) :
    Comp g (Arr g (Positive.Offers i.code g) (Counter.R i.code g)) (.run (negative i) initial) := by
  obtain ⟨t,ht,ok⟩ := (proofTerm i).sound g (Counter.R i.code g) origin initial
  rw [meaning] at ok
  refine ⟨_,.bind ht .lam,?_⟩
  intro k hk
  obtain ⟨z,hz,good⟩ := Analysis.bodySound i.code g (ρ := extend k (extend t initial))
    (fun _ => 0) (fun _ _ _ => False) hk ok rfl
  exact ⟨z,.beta hz,good⟩

def liftedTyped : Check (ceiling n) [annotation Counter.Op] (Positive.lift i.code (negative i))
    (annotation Counter.Pre) :=
  .bind (negativeTyped i)
    (.lam (.bind (a := annotation (Positive.GuardT i.code))
      (.lam (.lam (legacy (one n) (Positive.handlerTyped i.code))))
      (.call (a := annotation (Positive.GuardT i.code)) rfl rfl)))

theorem liftedSound (g : Stream) :
    Comp g (Arr g (Counter.Protect i.code g) (Counter.R i.code g))
      (.run (Positive.lift i.code (negative i)) initial) := by
  obtain ⟨u,hu,ok⟩ := negativeSound i g
  refine ⟨_,.bind hu .lam,?_⟩
  intro k hk
  obtain ⟨y,hy,good⟩ := ok _ (Positive.offers i.code g u k hk)
  exact ⟨y,.beta (.bind .lam (.call hy)),good⟩

def oracle : Native.Ask.Source (ceiling n) where
  term := Counter.answer i.code (Positive.lift i.code (negative i))
  typed := .bind (liftedTyped i)
    (.bind (a := annotation Counter.Guard) (.lam (.lam (legacy (one n) (Counter.respondTyped i.code))))
      (.call (a := annotation Counter.Guard) rfl rfl))

theorem computes (g : Stream) :
    ∃ m, Run g (.run (oracle i).term initial) (.num m) ∧
      test i.code (g (m+1)) (g m) ≠ 1 := by
  obtain ⟨u,hu,ok⟩ := liftedSound i g
  obtain ⟨_,ha,m,rfl,bad⟩ := ok _ (Counter.protects i.code g u)
  exact ⟨m,.bind hu (.bind .lam (.call ha)),bad⟩

theorem correct : Native.Ask.Correct (test i.code) (oracle i) := by
  intro g m h
  obtain ⟨l,run,bad⟩ := computes i g
  exact Data.num.inj (run.unique h) ▸ bad

theorem size :
    Arith.nodes (oracle i).term =
      Arith.nodes (proofTerm i).term + Positive.cost i.code + 2*Arith.budget i.code + 224 := by
  change Arith.nodes (Counter.answer i.code (Positive.lift i.code (negative i))) = _
  rw [Counter.answerNodes,Positive.liftNodes,Positive.count]
  rw [negative,Arith.nodes,Arith.nodes,Analysis.bodySize]
  omega

end Aperture.Tier.Source.Target
