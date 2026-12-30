import GradedClocks.Internal.ApertureTier

/-! Bounded verification of hereditary type substitution. The producer may
perform hereditary normalization; checking recurses only on the supplied
finite certificate, with no hereditary evaluator in its definition. -/
namespace FiniteTrace.TypeNormalizationCertificate
open Aperture.Tier

inductive Cert where
  | ground
  | var
  | arr (left right : Cert)
  | all (body : Cert)
  | appNo (body : Cert)
  | appYes (body selected : Cert)
  deriving Repr, DecidableEq

/-- A certificate verifier with purely structural recursion. The recursive
call in the selected positive application is on a proper certificate
subterm, regardless of the input type/grade size. -/
def check (j c : Nat) (a u : Ty) : Cert → Option Ty
  | .ground => match u with
      | .ground => some .ground
      | _ => none
  | .var => match u with
      | .var i => some (if j=0 then if c=i then a else .var (lower c i) else .var i)
      | _ => none
  | .arr l r => match u with
      | .arr x y => do
          let x' ← check j c a x l
          let y' ← check j c a y r
          pure (.arr x' y')
      | _ => none
  | .all t => match u with
      | .all k x => (check j (raised j c k) (operand j k a) x t).map (.all k)
      | _ => none
  | .appNo t => match u with
      | .app k f x => do
          let v ← check j (localCut j c k) (argOperand j a k) x t
          if j=k+1 ∧ c=f then none
          else some (.app k (if j=k+1 then lower c f else f) v)
      | _ => none
  | .appYes t sel => match u with
      | .app k f x => do
          let v ← check j (localCut j c k) (argOperand j a k) x t
          if j=k+1 ∧ c=f then check k 0 v a sel else none
      | _ => none

private theorem instGround' (j c : Nat) (a : Ty) : inst j c a .ground = .ground := by cases j <;> rfl
private theorem instVar' (j c i : Nat) (a : Ty) : inst j c a (.var i) =
    (if j=0 then if c=i then a else .var (lower c i) else .var i) := by cases j <;> rfl
private theorem instArr' (j c : Nat) (a x y : Ty) : inst j c a (.arr x y) =
    .arr (inst j c a x) (inst j c a y) := by cases j <;> rfl
private theorem instAll' (j c k : Nat) (a x : Ty) : inst j c a (.all k x) =
    .all k (inst j (raised j c k) (operand j k a) x) := by cases j <;> rfl
private theorem instApp' (j c k f : Nat) (a x : Ty) : inst j c a (.app k f x) =
    let v := inst j (localCut j c k) (argOperand j a k) x
    if j=k+1 ∧ c=f then inst k 0 v a else .app k (if j=k+1 then lower c f else f) v := by
  cases j with
  | zero => simp [inst,splice]
  | succ j =>
    simp only [inst,splice,Nat.succ.injEq]
    split <;> rename_i h
    · subst k
      split <;> simp_all
    · simp_all

/-- Verification returns the actual hereditary substitution result, never
an unverified type supplied by an external evaluator. -/
theorem sound (t : Cert) {j c : Nat} {a u v : Ty} (h : check j c a u t = some v) :
    v = inst j c a u := by
  induction t generalizing j c a u v with
  | ground =>
    cases u <;> simp [check] at h
    subst v
    exact (instGround' j c a).symm
  | var => cases u <;> simp_all [check,instVar']
  | arr l r ihl ihr =>
    cases u <;> simp [check] at h
    rename_i x y
    cases ex : check j c a x l with
    | none => simp [ex] at h
    | some x' =>
      cases ey : check j c a y r with
      | none => simp [ex,ey] at h
      | some y' =>
        simp [ex,ey] at h; subst v
        rw [instArr',ihl ex,ihr ey]
  | all t ih =>
    cases u <;> simp [check] at h
    rename_i k x
    cases e : check j (raised j c k) (operand j k a) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h; subst v
      rw [instAll',ih e]
  | appNo t ih =>
    cases u <;> simp [check] at h
    rename_i k f x
    cases e : check j (localCut j c k) (argOperand j a k) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h
      by_cases hs : j=k+1 ∧ c=f
      · simp [hs] at h
      · simp_all [instApp',ih e]
  | appYes t sel ih ihsel =>
    cases u <;> simp [check] at h
    rename_i k f x
    cases e : check j (localCut j c k) (argOperand j a k) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h
      by_cases hs : j=k+1 ∧ c=f
      · simp [hs] at h
        rw [instApp',ite_eq_left hs,← ih e]
        exact ihsel h
      · simp [hs] at h

/-- Produce the finite certificate by the original grade/size recursion.
The output may be large; only the verifier is structurally bounded by its
supplied certificate. -/
def build (j c : Nat) (a u : Ty) : Cert × Ty :=
  match u with
  | .ground => (.ground,.ground)
  | .var i => (.var,if j=0 then if c=i then a else .var (lower c i) else .var i)
  | .arr x y =>
    let l := build j c a x
    let r := build j c a y
    (.arr l.1 r.1,.arr l.2 r.2)
  | .all k x =>
    let r := build j (raised j c k) (operand j k a) x
    (.all r.1,.all k r.2)
  | .app k f x =>
    let b := build j (localCut j c k) (argOperand j a k) x
    if _h : j=k+1 ∧ c=f then
      let r := build k 0 b.2 a
      (.appYes b.1 r.1,r.2)
    else (.appNo b.1,.app k (if j=k+1 then lower c f else f) b.2)
termination_by (j,sizeOf u)
decreasing_by all_goals first | apply Prod.Lex.right; simp; omega | apply Prod.Lex.left; omega

theorem complete (j c : Nat) (a u : Ty) :
    check j c a u (build j c a u).1 = some (build j c a u).2 := by
  fun_induction build j c a u <;> simp_all +zetaDelta [check]

/-- Verified normalization certificate for the literal source type. -/
def certificate (j c : Nat) (a u : Ty) : Cert := (build j c a u).1

theorem certificateCorrect (j c : Nat) (a u : Ty) :
    check j c a u (certificate j c a u) = some (inst j c a u) := by
  unfold certificate
  rw [complete]
  congr 1
  exact sound _ (complete j c a u)


/-- There is only one accepted certificate for the given type substitution.
This matters when certificates decorate a numerical notation without
creating duplicate positions. -/
theorem exactBuild (t : Cert) {j c : Nat} {a u v : Ty}
    (h : check j c a u t = some v) : build j c a u = (t,v) := by
  induction t generalizing j c a u v with
  | ground =>
    cases u <;> simp [check] at h
    subst v
    rw [build]
  | var =>
    cases u <;> simp [check] at h
    subst v
    rw [build]
  | arr l r ihl ihr =>
    cases u <;> simp [check] at h
    rename_i x y
    cases ex : check j c a x l with
    | none => simp [ex] at h
    | some x' =>
      cases ey : check j c a y r with
      | none => simp [ex,ey] at h
      | some y' =>
        simp [ex,ey] at h; subst v
        rw [build,ihl ex,ihr ey]
  | all t ih =>
    cases u <;> simp [check] at h
    rename_i k x
    cases e : check j (raised j c k) (operand j k a) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h; subst v
      rw [build,ih e]
  | appNo t ih =>
    cases u <;> simp [check] at h
    rename_i k f x
    cases e : check j (localCut j c k) (argOperand j a k) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h
      by_cases hs : j=k+1 ∧ c=f
      · simp [hs] at h
      · simp_all
        rw [build,ih e]
        simp [h.2]; exact h.1
  | appYes t sel ih ihsel =>
    cases u <;> simp [check] at h
    rename_i k f x
    cases e : check j (localCut j c k) (argOperand j a k) x t with
    | none => simp [e] at h
    | some w =>
      simp [e] at h
      by_cases hs : j=k+1 ∧ c=f
      · simp [hs] at h
        rw [build,ih e]
        simp [hs,ihsel h]
      · simp [hs] at h

theorem unique {j c : Nat} {a u : Ty} {t t' : Cert} {v v' : Ty}
    (h : check j c a u t = some v) (h' : check j c a u t' = some v') : t=t' := by
  exact congrArg Prod.fst ((exactBuild t h).symm.trans (exactBuild t' h'))

#print axioms sound
#print axioms complete
#print axioms certificateCorrect
#print axioms exactBuild
#print axioms unique
end FiniteTrace.TypeNormalizationCertificate
