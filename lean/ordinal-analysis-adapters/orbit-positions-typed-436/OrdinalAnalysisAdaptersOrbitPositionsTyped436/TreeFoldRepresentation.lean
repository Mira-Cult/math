import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentationStability
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTreeReductions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
universe u v w
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R A : Ty}

theorem appsConv {x y : Term} (h : PureConv x y) (xs : List Term) (p : ∀ t∈xs,Pure t) :
    PureConv (apps x xs) (apps y xs) := by
  induction xs generalizing x y with
  | nil => exact h
  | cons a xs ih => exact ih (h.appL (p a (by simp))) (fun t ht=>p t (List.mem_cons_of_mem _ ht))
theorem valuesPure {l : List Ty} (xs : Values g Δ Γ l) : ∀ t∈xs.terms,Pure t := by
  induction xs with
  | nil => simp [Values.terms]
  | cons x xs ih =>
    intro t p
    rcases List.mem_cons.mp p with rfl|hp
    · exact x.pure
    · exact ih t hp

theorem lFoldConv {x y : Tm g Δ Γ L} (h : PureConv x.term y.term) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) : PureConv (lFold x hR hs).term (lFold y hR hs).term := by
  rw [lFoldTerm,lFoldTerm]
  exact appsConv (h.spec R) _ (valuesPure hs)

def foldFamily (f : Tm g Δ Γ (.arr A L)) (ha : Graded g Δ A .star) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) : Tm g Δ Γ (.arr A R) :=
  Tm.lam ha (lFold ((f.weak A).app (Tm.var 0 rfl ha)) hR (hs.weak A))

theorem foldFamilyTerm (f : Tm g Δ Γ (.arr A L)) (ha : Graded g Δ A .star) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) : (foldFamily f ha hR hs).term = branchBody A f.term R hs.terms := by
  change Term.lam A (lFold ((f.weak A).app (Tm.var 0 rfl ha)) hR (hs.weak A)).term = _
  have e := lFoldTerm ((f.weak A).app (Tm.var 0 rfl ha)) hR (hs.weak A)
  rw [e,Values.weakTerms]
  rfl

theorem foldFamilyApply (f : Tm g Δ Γ (.arr A L)) (ha : Graded g Δ A .star) (hR : Graded g Δ R .star)
    (hs : Values g Δ Γ (LHandlers R)) (x : Tm g Δ Γ A) :
    PureConv ((foldFamily f ha hR hs).app x).term (lFold (f.app x) hR hs).term := by
  apply Red.pureConv _ ((foldFamily f ha hR hs).app x).pure
  have e : ((foldFamily f ha hR hs).app x).term = .app (branchBody A f.term R hs.terms) x.term :=
    congrArg (fun t=>Term.app t x.term) (foldFamilyTerm f ha hR hs)
  rw [e]
  refine (beta _ _ x.term).trans ?_
  unfold Term.plug
  rw [appsSub]
  simp only [Term.sub,termSubRen,termSubId,List.map_map,Function.comp_def]
  rw [show (fun t : Term=>t)=id from rfl,List.map_id]
  have ht := lFoldTerm (f.app x) hR hs
  exact (congrArg (fun t=>Red (apps (.spec (.app f.term x.term) R) hs.terms) t) ht).mpr (.refl _)


namespace Abstract
open NativeLongAsk.ParametricPR.Typed (cn)
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- Mathematical target algebra of a fold on class-a trees. The high
operation accepts the actual smaller-class domain. -/
structure Target (a : I) (S : Type w) where
  zero : S
  succ : S→S
  num : (Nat→S)→S
  high : (b : {b:I // lt b a}) → (ClassTree wf b.val→S)→S

noncomputable def Target.fold {a : I} {S : Type w} (t : Target wf a S) :
    RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val) → S :=
  RawTree.rec (motive:=fun _=>S) t.zero (fun _ x=>t.succ x) (fun _ f=>t.num f) (fun b _ f=>t.high b f)

structure FoldAlgebra (a : I) (S : Type w) (R : Ty) (target : Target wf a S) where
  hR : Graded g [] R .star
  z : ClosedTm g R
  s : ClosedTm g (.arr R R)
  n : ClosedTm g (.arr (.arr CN R) R)
  h : ClosedTm g (arrows [CN,.arr W R] R)
  rep : ClosedTm g R → S→Prop
  conversion : ∀ {x y : ClosedTm g R} {v : S},PureConv x.term y.term→rep y v→rep x v
  zeroLaw : rep z target.zero
  succLaw : ∀ x v,rep x v→rep (s.app x) (target.succ v)
  numLaw : ∀ f v,(∀ n (k : ClosedTm g CN),NumRep n k.term→rep (f.app k) (v n))→rep (n.app f) (target.num v)
  highLaw : ∀ b (k : ClosedTm g CN) f v,NumRep (sys.label b.val) k.term→(∀ t w,GlobalRep wf sys b.val w t→rep (f.app w) (v t))→rep ((h.app k).app f) (target.high b v)

variable {a : I} {S : Type w} {R : Ty} {target : Target wf a S}
def FoldAlgebra.handlers (alg : FoldAlgebra wf sys a S R target) : Values g [] [] (LHandlers R) :=
  .cons alg.z (.cons alg.s (.cons alg.n (.cons alg.h .nil)))
def FoldAlgebra.run (alg : FoldAlgebra wf sys a S R target) (x : ClosedTm g L) : ClosedTm g R :=
  lFold x alg.hR (FoldAlgebra.handlers wf sys alg)

/-- Genuine representation theorem for the actual pure L eliminator,
proved by structural induction on arbitrary-branching abstract trees.
The caller supplies only the local laws of its chosen algebra. -/
theorem foldRepRaw (alg : FoldAlgebra wf sys a S R target)
    (t : RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val)) (x : ClosedTm g L)
    (hr : rawRep wf sys a (fun c _=>representations wf sys c) t x) : alg.rep ((FoldAlgebra.run wf sys alg) x) (target.fold wf t) := by
  induction t generalizing x with
  | zero =>
    change PureConv x.term (lZero (g:=g) (Δ:=[]) (Γ:=[])).term at hr
    apply alg.conversion (lFoldConv hr alg.hR (FoldAlgebra.handlers wf sys alg))
    exact alg.conversion ((lZeroBeta alg.hR alg.z alg.s alg.n alg.h).pureConv ((FoldAlgebra.run wf sys alg) lZero).pure) alg.zeroLaw
  | succ t ih =>
    change ∃ y : ClosedTm g L,PureConv x.term (lSucc y).term ∧ rawRep wf sys a (fun c _=>representations wf sys c) t y at hr
    obtain ⟨y,e,hy⟩ := hr
    apply alg.conversion (lFoldConv e alg.hR (FoldAlgebra.handlers wf sys alg))
    exact alg.conversion (y:=alg.s.app ((FoldAlgebra.run wf sys alg) y)) ((lSuccBeta y alg.hR alg.z alg.s alg.n alg.h).pureConv ((FoldAlgebra.run wf sys alg) (lSucc y)).pure)
      (alg.succLaw _ _ (ih y hy))
  | num ts ih =>
    change ∃ f : ClosedTm g (.arr CN L),PureConv x.term (lNum f).term ∧ ∀ n (k : ClosedTm g CN),NumRep n k.term→rawRep wf sys a (fun c _=>representations wf sys c) (ts n) (f.app k) at hr
    obtain ⟨f,e,hf⟩ := hr
    apply alg.conversion (lFoldConv e alg.hR (FoldAlgebra.handlers wf sys alg))
    let branch := foldFamily f (cnGraded _ _) alg.hR (FoldAlgebra.handlers wf sys alg)
    have eq : (alg.n.app branch).term = .app alg.n.term (branchBody CN f.term R [alg.z.term,alg.s.term,alg.n.term,alg.h.term]) :=
      congrArg (Term.app alg.n.term) (foldFamilyTerm f (cnGraded _ _) alg.hR (FoldAlgebra.handlers wf sys alg))
    apply alg.conversion (y:=alg.n.app branch)
    · rw [eq]; exact (lNumBeta f alg.hR alg.z alg.s alg.n alg.h).pureConv ((FoldAlgebra.run wf sys alg) (lNum f)).pure
    apply alg.numLaw
    intro n k hk
    exact alg.conversion (foldFamilyApply f (cnGraded _ _) alg.hR (FoldAlgebra.handlers wf sys alg) k) (ih n _ (hf n k hk))
  | high b ts ih =>
    change ∃ k : ClosedTm g CN,∃ f : ClosedTm g (.arr W L),NumRep (sys.label b.val) k.term ∧ PureConv x.term (lHigh k f).term ∧
      ∀ t w,GlobalRep wf sys b.val w t→rawRep wf sys a (fun c _=>representations wf sys c) (ts t) (f.app w) at hr
    obtain ⟨k,f,hk,e,hf⟩ := hr
    apply alg.conversion (lFoldConv e alg.hR (FoldAlgebra.handlers wf sys alg))
    let branch := foldFamily f (WG _ _) alg.hR (FoldAlgebra.handlers wf sys alg)
    have eq : ((alg.h.app k).app branch).term = .app (.app alg.h.term k.term)
        (branchBody W f.term R [alg.z.term,alg.s.term,alg.n.term,alg.h.term]) := by
      exact congrArg (Term.app (.app alg.h.term k.term)) (foldFamilyTerm f (WG _ _) alg.hR (FoldAlgebra.handlers wf sys alg))
    apply alg.conversion (y:=(alg.h.app k).app branch)
    · rw [eq]; exact (lHighBeta k f alg.hR alg.z alg.s alg.n alg.h).pureConv ((FoldAlgebra.run wf sys alg) (lHigh k f)).pure
    apply alg.highLaw _ _ _ _ hk
    intro t w ht
    exact alg.conversion (foldFamilyApply f (WG _ _) alg.hR (FoldAlgebra.handlers wf sys alg) w) (ih t _ (hf t w ht))

#print axioms foldRepRaw
end Abstract
end NativeLongAsk.IterativeCollapseTerms
