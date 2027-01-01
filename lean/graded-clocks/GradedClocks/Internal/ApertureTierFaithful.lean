import GradedClocks.Internal.ApertureTier
set_option autoImplicit false
namespace Aperture.Tier.Faithful

abbrev Depth := Nat → Nat
abbrev A := Depth → Ty

def inc (δ : Depth) (j : Nat) : Depth :=
  fun k => if k=j then δ k+1 else δ k

def index (δ : Depth) (j : Nat) (l : Int) : Nat :=
  (Int.ofNat (δ j)-1-l).toNat

mutual
  def reflect : (j : Nat) → Int → Obj A j
    | 0,l => fun δ => .var (index δ 0 l)
    | j+1,l => fun x δ => .app j (index δ (j+1) l) (quote j x δ)
  def quote : (j : Nat) → Obj A j → Depth → Ty
    | 0,v,δ => v δ
    | j+1,v,δ => v (reflect j (Int.ofNat (δ j))) (inc δ j)
end

def model : Alg A where
  base := fun _=>.ground
  arrow := fun u v δ=>.arr (u δ) (v δ)
  forallR := fun j f δ=>.all j (f (reflect j (Int.ofNat (δ j))) (inc δ j))
  ap := fun _ f u=>f u

theorem modelStrict : Strict model := fun _ _ _=>rfl

def env (δ : Depth) : Dict A :=
  fun k i => reflect k (Int.ofNat (δ k)-1-Int.ofNat i)

/-- Signed levels also represent free indices beyond the displayed
finite depths, so this identity needs no scope hypothesis. -/
theorem envPush (δ : Depth) (j : Nat) :
    push (env δ) j (reflect j (Int.ofNat (δ j))) = env (inc δ j) := by
  funext k i
  by_cases e : k=j
  · subst k
    cases i with
    | zero => rw [push0]; unfold env; congr 1; simp [inc]
    | succ i => rw [pushS]; unfold env; congr 1; simp [inc]; omega
  · rw [pushN _ _ (Ne.symm e)]
    unfold env
    simp [inc,e]

theorem indexEnv (δ : Depth) (j i : Nat) :
    index δ j (Int.ofNat (δ j)-1-Int.ofNat i)=i := by
  unfold index
  have h : Int.ofNat (δ j)-1-(Int.ofNat (δ j)-1-Int.ofNat i)=Int.ofNat i := by omega
  rw [h]
  simp

theorem faithful (δ : Depth) (t : Ty) : sem model t (env δ) δ=t := by
  induction t generalizing δ with
  | ground => rfl
  | var i => change Ty.var (index δ 0 (Int.ofNat (δ 0)-1-Int.ofNat i))=Ty.var i; rw [indexEnv]
  | arr u v hu hv =>
    change Ty.arr (sem model u (env δ) δ) (sem model v (env δ) δ)=Ty.arr u v
    rw [hu,hv]
  | all j t ih =>
    change Ty.all j (sem model t (push (env δ) j (reflect j (Int.ofNat (δ j)))) (inc δ j))=Ty.all j t
    rw [envPush,ih]
  | app k f u ih =>
    change Ty.app k (index δ (k+1) (Int.ofNat (δ (k+1))-1-Int.ofNat f))
      (quote k (arg (sem model u) (env δ) k) δ) = Ty.app k f u
    rw [indexEnv]
    congr 1
    cases k with
    | zero => exact ih δ
    | succ k =>
      change sem model u (push (env δ) k (reflect k (Int.ofNat (δ k)))) (inc δ k)=u
      rw [envPush,ih]

/-- Separating model for all finite hereditary long terms. -/
theorem semInjective {a b : Ty}
    (h : ∀ Γ : Dict A, sem model a Γ=sem model b Γ) : a=b := by
  let δ : Depth := fun _=>0
  calc
    a = sem model a (env δ) δ := (faithful δ a).symm
    _ = sem model b (env δ) δ := congrFun (h _) δ
    _ = b := faithful δ b

#print axioms envPush
#print axioms faithful
#print axioms semInjective
end Aperture.Tier.Faithful
