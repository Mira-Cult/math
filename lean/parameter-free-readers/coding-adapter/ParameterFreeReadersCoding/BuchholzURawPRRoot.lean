import ParameterFreeReadersCoding.BuchholzURawPRMaximum

set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
attribute [local instance] Classical.propDecidable

def tagTestPR : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let a : PR 3 := .proj 2
  let yes := inc (.zero : PR 3)
  let odd := inc (add n n)
  let even := inc odd
  chooseZero n .zero (eqIf i even (eqIf a .zero yes .zero)
    (eqIf i odd (chooseZero (one legalPR a) .zero (two opaquePR n a)) .zero))

theorem tagTestExact (n i a : Nat) : eval3 tagTestPR n i a =
    if 0<n ∧ ∃ sep, i=rawTag n sep ∧ rawValid n sep (uncode a) then 1 else 0 := by
  unfold eval3 tagTestPR
  simp only [runChoose,runEq,runInc,runAdd,runOne,runTwo,opaquePRExact]
  change (if n=0 then 0 else if i=n+n+1+1 then if a=0 then 1 else 0
    else if i=n+n+1 then if unary legalPR a=0 then 0 else if opaqueBounds n (uncode a) then 1 else 0 else 0)=_
  have az:a=0 ↔ uncode a=.zero := by
    constructor
    · intro h; subst a; rw [uncode]
    · intro h; have h' := congrArg code h; rwa [code_uncode] at h'
  have legalBit : unary legalPR a = if Buchholz.Legal (uncode a) then 1 else 0 := by
    unfold unary legalPR
    simp only [runTwo,runOne]
    change test legalBody a (unary (tablePR legalBody) a)=_
    rw [tableEval,legalTableExact]
  rw [legalBit]
  have rhs : (∃ sep, i=rawTag n sep ∧ rawValid n sep (uncode a)) ↔
      (i=n+n+1+1 ∧ a=0) ∨ (i=n+n+1 ∧ Buchholz.Legal (uncode a) ∧ Bounds n (erase (uncode a))) := by
    constructor
    · rintro ⟨sep,hi,hv⟩
      cases sep
      · exact Or.inr ⟨by simpa [rawTag,Nat.two_mul,Nat.add_assoc] using hi,hv⟩
      · exact Or.inl ⟨by simpa [rawTag,Nat.two_mul,Nat.add_assoc] using hi,az.mpr hv⟩
    · rintro (⟨hi,ha⟩|⟨hi,ha⟩)
      · exact ⟨true,by simpa [rawTag,Nat.two_mul,Nat.add_assoc] using hi,az.mp ha⟩
      · exact ⟨false,by simpa [rawTag,Nat.two_mul,Nat.add_assoc] using hi,ha⟩
  simp only [rhs]
  by_cases h:n=0
  · simp [h]
  · have hn:0<n:=by omega
    have he : n+n+1+1≠n+n+1:=by omega
    have hne : n+n+1≠n+n+1+1:=by omega
    by_cases hi:i=n+n+1+1
    · simp [h,hn,hi]
    · by_cases hj:i=n+n+1
      · simp only [←opaqueBoundsExact]
        by_cases ha:Buchholz.Legal (uncode a) <;> cases hb:opaqueBounds n (uncode a) <;> simp [h,hn,hj,ha]
      · simp [h,hn,hi,hj]

def tagScanStep : PR 4 :=
  let acc : PR 4 := .proj 0
  let n : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let a : PR 4 := .proj 3
  chooseZero acc (three tagTestPR n i a) (inc .zero)

def tagScanPR : PR 3 := .recN .zero tagScanStep

theorem tagScanExact (N i a : Nat) :
    eval3 tagScanPR N i a =
      if ∃ n<N, 0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a) then 1 else 0 := by
  induction N with
  | zero=>change 0=_; simp
  | succ N ih=>
    change tagScanStep.eval (cons (eval3 tagScanPR N i a) (cons N (cons i (cons a Fin.elim0))))=_
    simp only [tagScanStep,runChoose,runThree,runInc]
    change (if eval3 tagScanPR N i a=0 then eval3 tagTestPR N i a else 1)=_
    rw [ih,tagTestExact]
    have hh : (∃ n<N+1, 0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)) ↔
        (∃ n<N, 0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)) ∨
        (0<N ∧ ∃ sep,i=rawTag N sep ∧ rawValid N sep (uncode a)) := by
      constructor
      · rintro ⟨n,hn,h⟩
        by_cases e:n=N
        · subst n; exact Or.inr h
        · exact Or.inl ⟨n,by omega,h⟩
      · rintro (⟨n,hn,h⟩|h)
        · exact ⟨n,by omega,h⟩
        · exact ⟨N,by omega,h⟩
    simp only [hh]
    by_cases h : ∃ n<N,0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)
    · rw [ite_eq_left h,ite_eq_left (Or.inl h)]
      rfl
    · rw [ite_eq_right h]
      have ho : ((∃ n<N,0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)) ∨
          (0<N ∧ ∃ sep,i=rawTag N sep ∧ rawValid N sep (uncode a))) ↔
          (0<N ∧ ∃ sep,i=rawTag N sep ∧ rawValid N sep (uncode a)) := ⟨fun e=>e.resolve_left h,Or.inr⟩
      simp only [ho,ite_true]

def encodedRootPR : PR 4 :=
  let N : PR 4 := .proj 0
  let i : PR 4 := .proj 1
  let a : PR 4 := .proj 2
  let t : PR 4 := .proj 3
  chooseZero (three tagScanPR (inc N) i a) .zero
    (eqIf t (two padPR i a) (inc .zero) .zero)

theorem encodedRootExact (N i a t : Nat) :
    eval4 encodedRootPR N i a t = if rootBit N i (uncode a) (uncode t) then 1 else 0 := by
  unfold eval4 encodedRootPR
  simp only [runChoose,runThree,runTwo,runEq,runInc]
  change (if eval3 tagScanPR (N+1) i a=0 then 0 else if t=test padPR i a then 1 else 0)=_
  rw [tagScanExact,padPRExact]
  have h : (∃ n<N+1, 0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)) ∧
      t=code (rawPad i (uncode a)) ↔ rootBit N i (uncode a) (uncode t)=true := by
    rw [rootBitExact]
    constructor
    · rintro ⟨⟨n,hn,hp,sep,hi,hv⟩,eq⟩
      refine ⟨n,sep,hp,by omega,hi,hv,?_⟩
      rw [eq,uncode_code]
    · rintro ⟨n,sep,hp,hn,hi,hv,eq⟩
      refine ⟨⟨n,by omega,hp,sep,hi,hv⟩,?_⟩
      exact (code_uncode t).symm.trans (congrArg code eq)
  by_cases ht : ∃ n<N+1, 0<n ∧ ∃ sep,i=rawTag n sep ∧ rawValid n sep (uncode a)
  · by_cases he : t=code (rawPad i (uncode a))
    · have hr:=h.mp ⟨ht,he⟩
      simp only [ite_eq_left ht,Nat.one_ne_zero,ite_false,ite_eq_left he,hr,ite_true]
    · have hr : rootBit N i (uncode a) (uncode t)=false := by
        cases e:rootBit N i (uncode a) (uncode t)
        · rfl
        · exact False.elim (he (h.mpr e).2)
      simp only [ite_eq_left ht,Nat.one_ne_zero,ite_false,ite_eq_right he,hr,Bool.false_eq_true]
  · have hr : rootBit N i (uncode a) (uncode t)=false := by
      cases e:rootBit N i (uncode a) (uncode t)
      · rfl
      · exact False.elim (ht (h.mpr e).1)
    simp only [ite_eq_right ht,ite_true,hr,Bool.false_eq_true,ite_false]

#print axioms encodedRootExact
end ParameterFreeReaders.Buchholz.Relative
