import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTreeShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I))

def appendRaw : RawTerm→RawTerm→RawTerm
  | .zero,y=>y
  | .cons i a t,y=>.cons i a (appendRaw t y)

theorem appendZero (t : RawTerm) : appendRaw t .zero=t := by
  induction t with
  | zero=>rfl
  | cons i a t ia it=>simp [appendRaw,it]
theorem appendNonzero (x y : RawTerm) (hy : y≠.zero) : appendRaw x y≠.zero := by cases x <;> simp [appendRaw,hy]

theorem domainAppend (x y : RawTerm) (hy : y≠.zero) : domain C (appendRaw x y)=domain C y := by
  induction x with
  | zero=>rfl
  | cons i a t ia it=>
    have hz:=appendNonzero t y hy
    cases eq : appendRaw t y with
    | zero=>contradiction
    | cons j b s=>
      change domain C (.cons i a (appendRaw t y))=_
      rw [eq,domain,←eq,it]

theorem branchAppend (x y : RawTerm) (hy : y≠.zero) (z : BranchInput) :
    branch C (appendRaw x y) z=appendRaw x (branch C y z) := by
  induction x with
  | zero=>rfl
  | cons i a t ia it=>
    have hz:=appendNonzero t y hy
    cases eq : appendRaw t y with
    | zero=>contradiction
    | cons j b s=>
      change branch C (.cons i a (appendRaw t y)) z = .cons i a (appendRaw t (branch C y z))
      rw [eq,branch,←eq,it]

theorem shapeAddRaw {b : Tags I}
    (x y : RawTree {c:Tags I // beforeTag c b} (fun c=>ClassTree wf c.val)) (r s : RawTerm)
    (hx : shapeRaw C wf b (fun c _=>RawShape C wf c) x r)
    (hy : shapeRaw C wf b (fun c _=>RawShape C wf c) y s) :
    shapeRaw C wf b (fun c _=>RawShape C wf c) (RawTree.add x y) (appendRaw r s) := by
  induction y generalizing s with
  | zero=>
    change s=.zero at hy
    subst s
    rw [appendZero]
    exact hx
  | succ t ih=>
    change domain C s=.successor ∧ shapeRaw C wf b (fun c _=>RawShape C wf c) t (branch C s (.num 0)) at hy
    have nz : s≠.zero := by intro e; subst s; simp [domain] at hy
    change domain C (appendRaw r s)=.successor ∧ shapeRaw C wf b (fun c _=>RawShape C wf c) (RawTree.add x t) (branch C (appendRaw r s) (.num 0))
    exact ⟨(domainAppend C r s nz).trans hy.1,(branchAppend C r s nz (.num 0)).symm ▸ ih _ hy.2⟩
  | num f ih=>
    change domain C s=.numeric ∧ ∀ n,shapeRaw C wf b (fun c _=>RawShape C wf c) (f n) (branch C s (.num n)) at hy
    have nz : s≠.zero := by intro e; subst s; simp [domain] at hy
    change domain C (appendRaw r s)=.numeric ∧ ∀ n,shapeRaw C wf b (fun c _=>RawShape C wf c) (RawTree.add x (f n)) (branch C (appendRaw r s) (.num n))
    exact ⟨(domainAppend C r s nz).trans hy.1,fun n=>(branchAppend C r s nz (.num n)).symm ▸ ih n _ (hy.2 n)⟩
  | high i f ih=>
    change domain C s=.high i.val.val ∧ ∀ x p,RawShape C wf i.val x p→shapeRaw C wf b (fun c _=>RawShape C wf c) (f p) (branch C s (.high x)) at hy
    have nz : s≠.zero := by intro e; subst s; simp [domain] at hy
    change domain C (appendRaw r s)=.high i.val.val ∧ ∀ y p,RawShape C wf i.val y p→shapeRaw C wf b (fun c _=>RawShape C wf c) (RawTree.add x (f p)) (branch C (appendRaw r s) (.high y))
    exact ⟨(domainAppend C r s nz).trans hy.1,fun y p h=>(branchAppend C r s nz (.high y)).symm ▸ ih p _ (hy.2 y p h)⟩

theorem shapeAdd {b : Tags I} {x y : ClassTree wf b} {r s : RawTerm} (hx : RawShape C wf b r x) (hy : RawShape C wf b s y) :
    RawShape C wf b (appendRaw r s) (ClassTree.add wf x y) := by
  rw [rawShapeEq C wf] at hx hy ⊢
  rw [ClassTree.add,ClassTree.unrollRoll]
  exact shapeAddRaw C wf _ _ _ _ hx hy

theorem repeatRawAppend (i : Nat) (a : RawTerm) (n : Nat) :
    appendRaw (repeatRaw i a n) (principal i a)=repeatRaw i a (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [repeatRaw,appendRaw,ih]

theorem shapeRepeat {b : Tags I} {a : RawTerm} {x : ClassTree wf b} (h : RawShape C wf b (principal b.val a) x) (n : Nat) :
    RawShape C wf b (repeatRaw b.val a n) (ClassTree.repeatTree wf x n) := by
  induction n with
  | zero=>exact (shapeZero C wf _ _).mpr rfl
  | succ n ih=>
    rw [←repeatRawAppend]
    exact shapeAdd C wf ih h

#print axioms shapeAdd
#print axioms shapeRepeat
end NativeLongAsk.IterativeCollapseTerms.Abstract
