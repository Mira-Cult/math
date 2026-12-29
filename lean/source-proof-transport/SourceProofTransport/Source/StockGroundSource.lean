import SourceProofTransport.Source.StockGroundTarget

/-! Private unrun source-to-target syntactic lifting and substitution.
Sort-indexed context insertion is not target slot deletion. -/
namespace StockGroundSource
open Z3Source RichGentzen StockGroundTarget

def insertName (ν : Names) (s : SortTy) (i : Nat) (w : E) : Names :=
  fun t j =>
    if t = s then
      if j < i then ν t j
      else if j = i then w else ν t (j-1)
    else ν t j

theorem insertEnter (ν : Names) (s t : SortTy) (i : Nat) (w : E) :
    enter (insertName ν s i w) t =
      insertName (enter ν t) s (under s t i) (w.up 0) := by
  funext u j
  by_cases st : s = t
  · subst t
    by_cases us : u = s
    · subst u
      cases j with
      | zero => simp [insertName,enter,under]
      | succ j =>
        by_cases lj : j < i
        · have h : j+1 < i+1 := by omega
          simp [insertName,enter,under,lj,h]
        · by_cases ej : j = i
          · subst j
            simp [insertName,enter,under]
          · have n1 : ¬ j+1 < i+1 := by omega
            have n3 : j ≠ 0 := by omega
            simp [insertName,enter,under,lj,ej,n1,n3]
    · simp [insertName,enter,us]
  · by_cases ut : u = t
    · subst u
      have ts : t ≠ s := Ne.symm st
      cases j <;> simp [insertName,enter,ts]
    · by_cases us : u = s
      · subst u
        by_cases lj : j < i
        · simp [insertName,enter,under,st,lj]
        · by_cases ej : j = i
          · simp [insertName,enter,under,st,ej]
          · simp [insertName,enter,under,st,lj,ej]
      · simp [insertName,enter,ut,us]

theorem enterAsInsert (ν : Names) (s : SortTy) :
    enter ν s = insertName (fun t i => (ν t i).up 0) s 0 (.slot 0) := by
  funext t i
  by_cases h : t = s
  · subst t
    cases i <;> simp [enter,insertName]
  · simp [enter,insertName,h]

theorem numCongr {ν μ : Names} (h : ∀ i, ν .nat i = μ .nat i) (a : NumTm) :
    num ν a = num μ a := by
  induction a with
  | var i => exact h i
  | zero => rfl
  | succ a ih => simp only [num,ih]
  | add a b ih jh | mul a b ih jh => simp only [num,ih,jh]

theorem numLift (ν : Names) (i : Nat) (w : E) (a : NumTm) :
    num (insertName ν .nat i w) (a.lift i) = num ν a := by
  induction a with
  | var j =>
    by_cases h : i ≤ j
    · simp [NumTm.lift,num,insertName,h,show ¬ j+1 < i by omega,
        show j+1 ≠ i by omega]
    · have l : j < i := by omega
      simp [NumTm.lift,num,insertName,h,l]
  | zero => rfl
  | succ a ih => simp only [NumTm.lift,num,ih]
  | add a b ih jh | mul a b ih jh => simp only [NumTm.lift,num,ih,jh]

theorem tmLift (ν : Names) (s : SortTy) (i : Nat) (w : E) (a : Tm) :
    obj (insertName ν s i w) (a.lift s i) = obj ν a := by
  cases a with
  | num t =>
    cases s with
    | nat => exact numLift ν i w t
    | set r =>
      change num (insertName ν (.set r) i w) t = num ν t
      apply numCongr
      intro j
      simp [insertName]
  | setVar t j =>
    by_cases h : s = .set t
    · subst s
      by_cases l : i ≤ j
      · simp [Tm.lift,obj,insertName,l,show ¬ j+1 < i by omega,
          show j+1 ≠ i by omega]
      · simp [Tm.lift,obj,insertName,l,show j < i by omega]
    · simp [Tm.lift,obj,insertName,h,Ne.symm h]

theorem formLift (ν : Names) (s : SortTy) (i : Nat) (w : E) (a : Fm) :
    form (insertName ν s i w) (a.lift s i) = form ν a := by
  induction a generalizing ν i w with
  | bot => rfl
  | eq t x y | mem t x y => simp only [Fm.lift,form,tmLift]
  | neg a ih => simp only [Fm.lift,form,ih]
  | imp a b ih jh | and a b ih jh | or a b ih jh =>
    simp only [Fm.lift,form,ih,jh]
  | all t a ih | ex t a ih =>
    simp only [Fm.lift,form,insertEnter,ih]

theorem objLiftEnter (ν : Names) (s : SortTy) (a : Tm) :
    obj (enter ν s) (a.lift s 0) = (obj ν a).up 0 := by
  rw [enterAsInsert,tmLift]
  exact (objUp ν 0 a).symm

theorem liftTy (a : Tm) (s : SortTy) (i : Nat) :
    (a.lift s i).ty = a.ty := by
  cases a with
  | num a => cases s <;> rfl
  | setVar t j =>
    by_cases h : s = .set t ∧ i ≤ j <;> simp [Tm.lift,Tm.ty,h]

theorem numSubst (ν : Names) (i : Nat) (w a : NumTm) :
    num ν (NumTm.subst i w a) = num (insertName ν .nat i (num ν w)) a := by
  induction a with
  | var j =>
    by_cases e : j = i
    · subst j
      simp [NumTm.subst,num,insertName]
    · by_cases l : j < i
      · simp [NumTm.subst,num,insertName,e,l,show ¬ i < j by omega]
      · simp [NumTm.subst,num,insertName,e,l,show i < j by omega]
  | zero => rfl
  | succ a ih => simp only [NumTm.subst,num,ih]
  | add a b ih jh | mul a b ih jh => simp only [NumTm.subst,num,ih,jh]

theorem tmSubst (ν : Names) {s : SortTy} (i : Nat) (w a : Tm) (hw : w.ty = s) :
    obj ν (Tm.subst s i w a) = obj (insertName ν s i (obj ν w)) a := by
  cases w with
  | num w =>
    change SortTy.nat = s at hw
    subst s
    cases a with
    | num a => exact numSubst ν i w a
    | setVar t j => simp [Tm.subst,obj,insertName]
  | setVar e j =>
    change SortTy.set e = s at hw
    subst s
    cases a with
    | num a =>
      change num ν a = num (insertName ν (.set e) i (ν (.set e) j)) a
      apply numCongr
      intro u
      simp [insertName]
    | setVar t k =>
      by_cases h : SortTy.set e = SortTy.set t
      · have h' : e = t := SortTy.set.inj h
        subst t
        by_cases q : k = i
        · subst k
          simp [Tm.subst,obj,insertName]
        · by_cases l : k < i
          · simp [Tm.subst,obj,insertName,q,l,show ¬ i < k by omega]
          · simp [Tm.subst,obj,insertName,q,l,show i < k by omega]
      · simp [Tm.subst,obj,insertName,h,Ne.symm h]

theorem formSubst (ν : Names) {s : SortTy} (i : Nat) (w : Tm) (a : Fm)
    (hw : w.ty = s) :
    form ν (a.subst s i w) = form (insertName ν s i (obj ν w)) a := by
  induction a generalizing ν i w with
  | bot => rfl
  | eq t x y | mem t x y => simp only [Fm.subst,form,tmSubst ν i w x hw,tmSubst ν i w y hw]
  | neg a ih => simp only [Fm.subst,form,ih (ν := ν) (i := i) (w := w) hw]
  | imp a b ih jh | and a b ih jh | or a b ih jh =>
    simp only [Fm.subst,form,ih (ν := ν) (i := i) (w := w) hw,jh (ν := ν) (i := i) (w := w) hw]
  | all t a ih | ex t a ih =>
    have hLift : (w.lift t 0).ty = s := (liftTy w t 0).trans hw
    have e := ih (ν := enter ν t) (i := under s t i) (w := w.lift t 0) hLift
    simp only [Fm.subst,form,insertEnter,← objLiftEnter ν t w,e]

theorem groundNum (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i)) (a : NumTm) :
    ClosedAt 0 (num ν a) := by
  induction a with
  | var i => exact h .nat i
  | zero => trivial
  | succ _ ih => exact ih
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih,jh⟩

theorem groundObj (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i)) (a : Tm) :
    ClosedAt 0 (obj ν a) := by
  cases a with
  | num a => exact groundNum ν h a
  | setVar s i => exact h (.set s) i

theorem openNames (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i))
    (s : SortTy) (w : E) :
    (fun t i => E.plug w 0 (enter ν s t i)) = insertName ν s 0 w := by
  funext t i
  by_cases e : t = s
  · subst t
    cases i with
    | zero => simp [enter,insertName,E.plug]
    | succ i => simp [enter,insertName,closedUp (h s i),closedPlug (h s i) w]
  · simp [enter,insertName,e,closedUp (h t i),closedPlug (h t i) w]

theorem formOpen (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i))
    (s : SortTy) (w : E) (hw : ClosedAt 0 w) (a : Fm) :
    E.plug w 0 (form (enter ν s) a) = form (insertName ν s 0 w) a :=
  (formPlug (enter ν s) w hw 0 a).trans
    (congrArg (fun ρ => form ρ a) (openNames ν h s w))

theorem formInstantiate (ν : Names) (h : ∀ s i, ClosedAt 0 (ν s i))
    {s : SortTy} (w : Tm) (hw : w.ty = s) (a : Fm) :
    E.plug (obj ν w) 0 (form (enter ν s) a) = form ν (a.subst s 0 w) :=
  (formOpen ν h s (obj ν w) (groundObj ν h w) a).trans
    (formSubst ν 0 w a hw).symm

end StockGroundSource