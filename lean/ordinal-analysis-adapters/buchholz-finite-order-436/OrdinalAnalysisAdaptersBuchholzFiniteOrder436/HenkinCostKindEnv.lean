import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostKindVisible
set_option autoImplicit false
set_option maxHeartbeats 150000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteTrace.LazyNumeric
open Aperture.Tier
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem NameRep.move {j A C : Nat} {x : Obj (Rel B) j} (bound : (kindSort j).level<B.level)
    (h : NameRep B j A x) (eq : Same B.table (kindSort j) A C) : NameRep B j C x := by
  cases j with
  | zero=>
    change x=Mem B A at h
    change x=Mem B C
    rw [h]
    funext v;apply propext
    exact ⟨Aperture.Names.Mixed.Member.replace bound eq,
      Aperture.Names.Mixed.Member.replace bound (Same.symm bound eq)⟩
  | succ j=>
    refine ⟨?_,?_⟩
    · intro t ht
      exact h.1 t (Aperture.Names.Mixed.Member.replace bound (Same.symm bound eq) ht)
    · intro X y hy
      exact (h.2 X y hy).trans (appSame bound eq (Same.refl (Nat.lt_of_succ_lt bound) X))

theorem emptyCandidate {P : Q B→Prop} (hp : ∀ v,¬P v) : Candidate P := by
  refine ⟨fun v h=>False.elim (hp v h),?_⟩
  intro fam hm
  obtain ⟨r,v,hv,h⟩:=hm Z
  exact False.elim (hp v h)

theorem emptyName (j : Nat) (bound : (kindSort j).level<B.level) :
    ∃ A : Nat,∀ t : Ob (lowerSort j),¬Aperture.Names.Mixed.Member B.table (lowerSort j) t A := by
  have low : (lowerSort j).level<B.level:=Nat.lt_of_succ_lt bound
  have h : Test B.table (lowerSort j) (fun _=>False) := by
    let t:=Atom.fresh (lowerSort j) base
    exact (Form.eq B.table low t t).neg.iffOf
      (fun y=>⟨fun h=>h (Same.refl low y.1),False.elim⟩)
  obtain ⟨A,hA⟩:=h.comprehension bound
  exact ⟨A,fun t=> (hA t).mp⟩

theorem someGoodName (j : Nat) (bound : (kindSort j).level<B.level) : ∃ A,NameGood B j A := by
  obtain ⟨A,hA⟩:=emptyName j bound
  refine ⟨A,?_⟩
  cases j with
  | zero=>exact emptyCandidate (fun v=>hA (raw v))
  | succ j=>
    refine ⟨fun t ht=>False.elim (hA t ht),?_⟩
    intro X _
    exact emptyCandidate (fun v ⟨t,_,h⟩=>hA t h)

def chosenObj (j : Nat) (bound : (kindSort j).level<B.level) (A : Nat)
    (h : NameValid B j A) : Obj (Rel B) j := Classical.choose (RepExists j bound A h)

theorem chosenRep (j : Nat) (bound : (kindSort j).level<B.level) (A : Nat)
    (h : NameValid B j A) : NameRep B j A (chosenObj j bound A h) :=
  Classical.choose_spec (RepExists j bound A h)

def defaultObj (B : Base) : (j : Nat)→Obj (Rel B) j
  | 0=>fun v=>v≠Z
  | _+1=>fun _ v=>v≠Z

theorem defaultGood (B : Base) (j : Nat) : ObjGood B j (defaultObj B j) := by
  have h : Candidate (fun v : Q B=>v≠Z) :=
    ⟨fun _ h=>h,fun fam _=>by change Join fam≠Z;unfold Join nodeM;exact Aperture.PRA.Equations.nz _⟩
  cases j with
  | zero=>exact h
  | succ j=>exact fun _ _ _ _=>h

def higherAlg (B : Base) (g : Nat) : Alg (Rel B) where
  base v:=v≠Z
  arrow:=Arrow
  forallR j P v := v≠Z ∧
    if j≤g then ∀ X x,NameRep B j X x→NameGood B j X→P x v
    else P (defaultObj B j) v
  ap _ F x:=F x

theorem higherStrict (B : Base) (g : Nat) : Strict (higherAlg B g) := by intro _ _ _;rfl
abbrev HSem (B : Base) (g : Nat) := sem (higherAlg B g)

abbrev Names := Nat→Nat→Nat
def pushNames (ρ : Names) (j A : Nat) : Names := fun k i=>
  if j=k then match i with | 0=>A | i+1=>ρ k i else ρ k i

def EnvRep (B : Base) (g : Nat) (α : Dict (Rel B)) (ρ : Names) : Prop :=
  (∀ j i,j≤g→NameRep B j (ρ j i) (α j i)) ∧
  (∀ j i,g<j→α j i=defaultObj B j)

def GoodEnv (B : Base) (α : Dict (Rel B)) : Prop := ∀ j i,ObjGood B j (α j i)

theorem pushRepLow {g j A : Nat} {α : Dict (Rel B)} {ρ : Names} {x : Obj (Rel B) j}
    (hj : j≤g) (hα : EnvRep B g α ρ) (hx : NameRep B j A x) :
    EnvRep B g (push α j x) (pushNames ρ j A) := by
  constructor
  · intro k i hk
    by_cases e : j=k
    · subst k
      cases i with
      | zero=>
        simp only [pushNames]
        exact (push0 α j x).symm ▸ hx
      | succ i=>
        simp only [pushNames]
        exact (pushS α j x i).symm ▸ hα.1 j i hj
    · simp only [pushNames,ite_eq_right e,pushN _ _ e]
      exact hα.1 k i hk
  · intro k i hk
    have e:j≠k := by omega
    rw [pushN _ _ e]
    exact hα.2 k i hk

theorem pushRepHigh {g j : Nat} {α : Dict (Rel B)} {ρ : Names}
    (hj : g<j) (hα : EnvRep B g α ρ) :
    EnvRep B g (push α j (defaultObj B j)) ρ := by
  constructor
  · intro k i hk
    have e:j≠k := by omega
    rw [pushN _ _ e];exact hα.1 k i hk
  · intro k i hk
    by_cases e:j=k
    · subst k
      cases i with
      | zero=>exact push0 _ _ _
      | succ i=>exact (pushS _ _ _ _).trans (hα.2 j i hj)
    · rw [pushN _ _ e];exact hα.2 k i hk

theorem pushGood {j : Nat} {α : Dict (Rel B)} {x : Obj (Rel B) j}
    (hα : GoodEnv B α) (hx : ObjGood B j x) :
    GoodEnv B (push α j x) := by
  intro k i
  by_cases e:j=k
  · subst k
    cases i with
    | zero=>exact (push0 α j x).symm ▸ hx
    | succ i=>exact (pushS α j x i).symm ▸ hα j i
  · rw [pushN _ _ e];exact hα k i

theorem atomPullback {Y W : Type} {a : Y→Assign.Map} {s : SortTy} {f : Y→Ob s}
    (j : W→Y) (h : Atom a s f) : Atom (fun w=>a (j w)) s (fun w=>f (j w)) := by
  obtain ⟨u,hu,h⟩:=h
  exact ⟨u,hu,fun w=>h (j w)⟩

theorem richPullback {Y W : Type} {a : Y→Assign.Map} (j : W→Y) (h : Rich a) :
    Rich (fun w=>a (j w)) := fun s x=>atomPullback j (h s x)

theorem termPullback {Y W : Type} {a : Y→Assign.Map} {v : Y→Q B}
    (j : W→Y) (h : Term a v) : Term (fun w=>a (j w)) (fun w=>v (j w)) :=
  h.pull (fun t=>atomPullback j t)

/-- A formula constructed only on the guarded subdomain is usable
under the literal guard on the original assignment space. -/
theorem formGuard {Y : Type} {a : Y→Assign.Map} {P Q : Y→Prop}
    (hp : Form B.table a P)
    (hq : Form B.table (fun y : {y // P y}=>a y.val) (fun y=>Q y.val)) :
    Form B.table a (fun y=>P y∧Q y) := by
  obtain ⟨x,hx,ht⟩:=hq
  have h : Form B.table a (fun y=>B.table.truth (Assign.fm (a y) x)) :=
    ⟨x,hx,fun _=>Iff.rfl⟩
  exact (Form.conj hp h).iffOf (fun y=>⟨fun ⟨hp,hq⟩=>⟨hp,(ht ⟨y,hp⟩).mp hq⟩,
    fun ⟨hp,hq⟩=>⟨hp,(ht ⟨y,hp⟩).mpr hq⟩⟩)

theorem pushNamesAtoms {Y : Type} {a : Y→Assign.Map} {ρ : Y→Names}
    {j g : Nat} {A : Y→Nat}
    (ta : Atom a (kindSort j) A)
    (hρ : ∀ k i,k≤g→Atom a (kindSort k) (fun y=>ρ y k i)) :
    ∀ k i,k≤g→Atom a (kindSort k) (fun y=>pushNames (ρ y) j (A y) k i) := by
  intro k i hk
  by_cases e:j=k
  · subst k
    cases i with
    | zero=>simpa [pushNames] using ta
    | succ i=>simpa [pushNames] using hρ j i hk
  · simpa [pushNames,e] using hρ k i hk

#print axioms pushRepLow
#print axioms someGoodName
#print axioms formGuard
end
end FiniteOrderAnalysis.HenkinCostAccessibility
