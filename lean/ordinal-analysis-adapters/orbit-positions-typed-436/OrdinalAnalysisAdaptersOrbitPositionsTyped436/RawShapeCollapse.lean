import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawShapeSeeds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I)) (e : Encoding I)

theorem principalDomainNonzero (i : Nat) (t : RawTerm) (h : t≠.zero) :
    domain C (principal i t) = (domain C t).collapse I i := by
  cases t with
  | zero=>contradiction
  | cons j a b=>rfl

theorem principalSuccBranch (i : Nat) (t : RawTerm) (hd : domain C t=.successor) (n : Nat) :
    branch C (principal i t) (.num n)=repeatRaw i (branch C t (.num 0)) (n+1) := by
  cases t with
  | zero=>simp [domain] at hd
  | cons j a b=>simp [principal,branch,hd,BranchInput.numValue]

theorem principalNumBranch (i : Nat) (t : RawTerm) (hd : domain C t=.numeric) (n : Nat) :
    branch C (principal i t) (.num n)=principal i (branch C t (.num n)) := by
  cases t with
  | zero=>simp [domain] at hd
  | cons j a b=>simp [principal,branch,hd]

/-- The abstract structural collapse has exactly the original raw
finite-term domain and branch rules, including the nonconstant high
iteration. No ordinal interpretation or typed representation is
assumed in this proof. -/
theorem collapseShapeRaw {a : Tags I}
    (x : RawTree {c:Tags I // beforeTag c a} (fun c=>ClassTree wf c.val)) (t : RawTerm)
    (h : shapeRaw C wf a (fun c _=>RawShape C wf c) x t) : ∀ i,
    RawShape C wf i (principal i.val t) (collapseRaw wf (seedFamily C wf e) x i) := by
  induction x generalizing t with
  | zero=>
    change t=.zero at h
    subst t
    exact seedShape C wf e
  | succ x ih=>
    change domain C t=.successor ∧ shapeRaw C wf a (fun c _=>RawShape C wf c) x (branch C t (.num 0)) at h
    intro i
    change RawShape C wf i (principal i.val t) (ClassTree.num wf (fun n=>ClassTree.repeatTree wf (collapseRaw wf (seedFamily C wf e) x i) (n+1)))
    apply (shapeNum C wf i _ _).mpr
    have nz : t≠.zero := by intro q; subst t; simp [domain] at h
    constructor
    · rw [principalDomainNonzero C _ _ nz,h.1]; rfl
    · intro n
      rw [principalSuccBranch C _ _ h.1]
      exact shapeRepeat C wf (ih _ h.2 i) _
  | num f ih=>
    change domain C t=.numeric ∧ ∀ n,shapeRaw C wf a (fun c _=>RawShape C wf c) (f n) (branch C t (.num n)) at h
    intro i
    change RawShape C wf i (principal i.val t) (ClassTree.num wf (fun n=>collapseRaw wf (seedFamily C wf e) (f n) i))
    apply (shapeNum C wf i _ _).mpr
    have nz : t≠.zero := by intro q; subst t; simp [domain] at h
    constructor
    · rw [principalDomainNonzero C _ _ nz,h.1]; rfl
    · intro n; rw [principalNumBranch C _ _ h.1]; exact ih n _ (h.2 n) i
  | high b f ih=>
    change domain C t=.high b.val.val ∧ ∀ z p,RawShape C wf b.val z p→shapeRaw C wf a (fun c _=>RawShape C wf c) (f p) (branch C t (.high z)) at h
    intro i
    change RawShape C wf i (principal i.val t) (if h : beforeTag b.val i then
      ClassTree.high wf h (fun p=>collapseRaw wf (seedFamily C wf e) (f p) i) else
      ClassTree.num wf (fun n=>collapseRaw wf (seedFamily C wf e) (f (Nat.rec (ClassTree.one wf b.val)
        (fun _ p=>collapseRaw wf (seedFamily C wf e) (f p) b.val) n)) i))
    have nz : t≠.zero := by intro q; subst t; simp [domain] at h
    by_cases hbi : beforeTag b.val i
    · rw [dite_eq_left hbi]
      apply (shapeHigh C wf hbi _ _).mpr
      constructor
      · rw [principalDomainNonzero C _ _ nz,h.1]; simp [Domain.collapse,beforeTag] at hbi ⊢
        exact hbi
      · intro z p hp
        rw [highRetained C nz h.1 hbi]
        exact ih p _ (h.2 z p hp) i
    · rw [dite_eq_right hbi]
      apply (shapeNum C wf i _ _).mpr
      have hfalse : I.before b.val.val i.val=false := Bool.eq_false_iff.mpr hbi
      constructor
      · rw [principalDomainNonzero C _ _ nz,h.1]; simp [Domain.collapse,hfalse]
      · intro n
        let seq : Nat→RawTerm := Nat.rec (unit I) (fun _ z=>principal b.val.val (branch C t (.high z)))
        let trees : Nat→ClassTree wf b.val := Nat.rec (ClassTree.one wf b.val) (fun _ p=>collapseRaw wf (seedFamily C wf e) (f p) b.val)
        have diag : ∀ n,RawShape C wf b.val (seq n) (trees n) := by
          intro n; induction n with
          | zero=>exact unitShape C wf b.val
          | succ n ih' => exact ih (trees n) _ (h.2 (seq n) (trees n) ih') b.val
        rw [highIterative C nz h.1 hfalse]
        exact ih (trees n) _ (h.2 (seq n) (trees n) (diag n)) i

theorem collapseShape {a i : Tags I} (x : ClassTree wf a) (t : RawTerm) (h : RawShape C wf a t x) :
    RawShape C wf i (principal i.val t) (collapse wf (seedFamily C wf e) x i) :=
  collapseShapeRaw C wf e _ _ ((rawShapeEq C wf a t x).mp h) i

#print axioms collapseShapeRaw
#print axioms collapseShape
end NativeLongAsk.IterativeCollapseTerms.Abstract
