import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalUniversalIntro
/-! Type transport across structurally identical functional matrices.
Only the list of component types is transported; no term or value is
recomputed. -/
set_option autoImplicit false
namespace Ground.Elementary

def Values.retype {xs ys : List Ty} (h : xs=ys) (v : Values xs) : Values ys := h ▸ v
def Pack.retype {Γ xs ys : List Ty} (h : xs=ys) (v : Pack Γ xs) : Pack Γ ys := h ▸ v

theorem Values.retype_cons {A : Ty} {xs ys : List Ty} (h : xs=ys) (a : Denote A) (v : Values xs) :
    (Values.cons a v).retype (congrArg (A::·) h)=Values.cons a (v.retype h) := by cases h; rfl

theorem Values.retype_append {xs ys xs' ys' : List Ty} (h : xs=xs') (k : ys=ys')
    (a : Values xs) (b : Values ys) :
    (a.append b).retype (by rw [h,k])=(a.retype h).append (b.retype k) := by cases h; cases k; rfl

theorem Values.retype_split {xs ys xs' ys' : List Ty} (h : xs=xs') (k : ys=ys')
    (a : Values (xs++ys)) :
    Values.split xs' (a.retype (by rw [h,k]))=
      ((Values.split xs a).1.retype h,(Values.split xs a).2.retype k) := by cases h; cases k; rfl

theorem Values.retype_call {xs ys xs' ys' : List Ty} (h : xs=xs') (k : ys=ys')
    (f : Values (ys.map (arrows xs))) (a : Values xs) :
    Values.call xs' ys' (f.retype (by rw [h,k])) (a.retype h)=
      (Values.call xs ys f a).retype k := by cases h; cases k; rfl

theorem Pack.retype_den {Γ xs ys : List Ty} (h : xs=ys) (p : Pack Γ xs)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (p.retype h).den f ρ=(p.den f ρ).retype h := by cases h; rfl

namespace Functional
open L2Logic.L2

theorem shapeSub0 (p : Form) (x : Nat) (t : NumTerm) : shape (p.subst0 x t)=shape p := by
  induction p <;> simp_all [Form.subst0,shape]
  split <;> first | rfl | simp_all [shape]

theorem shapeSub1 (p : Form) (X Y : Nat) : shape (p.subst1 X Y)=shape p := by
  induction p <;> simp_all [Form.subst1,shape]
  split <;> first | rfl | simp_all [shape]

theorem substW0 (p : Form) (x : Nat) (t : NumTerm) : (shape p).witness=(shape (p.subst0 x t)).witness :=
  (congrArg Shape.witness (shapeSub0 p x t)).symm
theorem substC0 (p : Form) (x : Nat) (t : NumTerm) : (shape p).counter=(shape (p.subst0 x t)).counter :=
  (congrArg Shape.counter (shapeSub0 p x t)).symm
theorem substW1 (p : Form) (X Y : Nat) : (shape p).witness=(shape (p.subst1 X Y)).witness :=
  (congrArg Shape.witness (shapeSub1 p X Y)).symm
theorem substC1 (p : Form) (X Y : Nat) : (shape p).counter=(shape (p.subst1 X Y)).counter :=
  (congrArg Shape.counter (shapeSub1 p X Y)).symm

#print axioms shapeSub0
#print axioms shapeSub1
end Functional
end Ground.Elementary
