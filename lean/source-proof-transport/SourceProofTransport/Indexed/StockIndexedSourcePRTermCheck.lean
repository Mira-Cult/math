import SourceProofTransport.Indexed.StockIndexedSourcePRWell

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRTermCheck
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourceScopeDemand (tm tmExact Fits var)
open StockIndexedSourcePRScope (numProfile levelPR levelExact termPR termExact coord)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (term)

def allowed {n : Nat} (s c : PR n) : PR n :=
  chooseZero (sub (inc s) (one lenPR c)) (inc .zero) .zero

theorem allowedExact {n : Nat} (s c : PR n) (args : Fin n → Nat) (S : SortTy) (C : Ctx)
    (ss : s.eval args=S.level) (cc : c.eval args=vec C) :
    (allowed s c).eval args = (C.allows S).toNat := by
  rw [allowed,runChoose,runSub,runInc,runOne,ss,cc,lenExact]
  simp only [PR.eval,Nat.sub_eq_zero_iff_le,Ctx.allows]
  by_cases w : S.level<C.length
  · rw [ite_eq_left (Nat.succ_le_of_lt w)]
    simp [w,runInc,PR.eval]
  · have no : ¬ S.level+1≤C.length := by omega
    simp [w,no]

theorem tmProfile (t : Tm) : (tm t).tagged=true ∧ (tm t).width=t.ty.level+1 ∧
    ∀ j, j≠t.ty.level → (tm t).depth j=0 := by
  cases t with
  | num a => exact numProfile a
  | setVar s j => simp [tm,var,Tm.ty]

theorem tmFitAt (t : Tm) (c : Ctx) :
    t.wf c=true ↔ (c.allows t.ty=true ∧ (tm t).depth t.ty.level≤c.depth t.ty) := by
  rw [← tmExact]
  obtain ⟨tag,width,support⟩ := tmProfile t
  simp only [Fits,tag,true_and,width,Ctx.allows,decide_eq_true_eq,Ctx.depth]
  constructor
  · rintro ⟨w,d⟩
    exact ⟨Nat.lt_of_succ_le w,d _⟩
  · rintro ⟨w,d⟩
    refine ⟨Nat.succ_le_of_lt w,?_⟩
    intro j
    by_cases eq : j=t.ty.level
    · subst j; exact d
    · rw [support _ eq]
      exact Nat.zero_le _

def termHasPR : PR 3 :=
  let t := PR.proj 0
  let s := PR.proj 1
  let c := PR.proj 2
  let need := termPR t (inc (inc s))
  eqIf (levelPR t) s (chooseZero (sub need (valuePR s c)) (allowed s c) .zero) .zero

set_option linter.unusedSimpArgs false in
theorem termHasExact (t : Tm) (s : SortTy) (C : Ctx) :
    run3 termHasPR (term t) s.level (vec C) = (t.has C s).toNat := by
  let args : Fin 3 → Nat := cons (term t) (cons s.level (cons (vec C) Fin.elim0))
  change termHasPR.eval args = _
  rw [termHasPR,runEq,levelExact (.proj 0) args t rfl]
  by_cases same : t.ty=s
  · have level : t.ty.level = (PR.proj (1 : Fin 3)).eval args := congrArg SortTy.level same
    rw [ite_eq_left level,runChoose,runSub,termExact (.proj 0) (inc (inc (.proj 1))) args t rfl,
      valueExact _ _ _ C rfl,allowedExact (.proj 1) (.proj 2) args s C rfl rfl]
    change (if coord (s.level+1+1) (tm t) - C.depth s=0 then (C.allows s).toNat else 0) = _
    have this : coord (s.level+1+1) (tm t)=(tm t).depth s.level := by
      unfold coord
      rw [ite_eq_right (by omega),ite_eq_right (by omega),show s.level+1+1-2=s.level by omega]
    rw [this]
    simp only [Nat.sub_eq_zero_iff_le,Tm.has,same,decide_true,Bool.and_true]
    by_cases depth : (tm t).depth s.level≤C.depth s
    · rw [ite_eq_left depth]
      have cast : t.wf C=true ↔ C.allows s=true := by simpa [same,depth] using tmFitAt t C
      cases a : C.allows s <;> cases b : t.wf C <;> simp_all
    · rw [ite_eq_right depth]
      have bad : t.wf C=false := by
        cases e : t.wf C
        · rfl
        · apply False.elim
          exact depth (by simpa only [same] using ((tmFitAt t C).1 e).2)
      simp [bad]
  · have miss : ¬ t.ty.level=(PR.proj (1 : Fin 3)).eval args :=
      fun e => same (SortTy.level_injective e)
    rw [ite_eq_right miss]
    simp [PR.eval,Tm.has,same]

#print axioms termHasExact
#print axioms allowedExact
end StockIndexedSourcePRTermCheck
