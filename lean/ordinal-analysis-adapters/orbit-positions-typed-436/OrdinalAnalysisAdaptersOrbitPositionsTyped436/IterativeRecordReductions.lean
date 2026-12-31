import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeElimination
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping TypeConfluence
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {l : List Ty}

@[simp] theorem castTerm {a b : Ty} (x : Tm g Δ Γ a) (h : a=b) : (x.cast h).term=x.term := by cases h; rfl

theorem Values.weakTerms (xs : Values g Δ Γ l) (c : Ty) :
    (xs.weak c).terms=xs.terms.map (Term.ren (·+1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Values.weak,Values.terms,ih,Tm.weak,Tm.rename]

theorem Values.weakTypeTerms (xs : Values g Δ Γ l) :
    xs.weakType.terms=xs.terms.map (Term.tyRen (·+1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Values.weakType,Values.terms,ih,Tm.weakType]

theorem appsTySub (t : Term) (xs : List Term) (f : Nat → Ty) :
    (apps t xs).tySub f = apps (t.tySub f) (xs.map (Term.tySub f)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp [apps,ih,Term.tySub]

theorem appsSub (t : Term) (xs : List Term) (f : Nat → Term) :
    (apps t xs).sub f = apps (t.sub f) (xs.map (Term.sub f)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp [apps,ih,Term.sub]

/-- Exact application to the physical Church record's actual value roster. -/
theorem recordElim (xs : Values g Δ Γ l) (h : ∀ a ∈ l, Graded g Δ a .star)
    (k : Tm g Δ Γ (arrows l b)) (hb : Graded g Δ b .star) :
    Red (((((mkRecord xs h).spec b hb).cast (recordPlug l b)).app k).term) (apps k.term xs.terms) := by
  let H := arrows (l.map (fun a => a.ren (·+1))) (.var 0)
  have hH : Graded g (.star::Δ) H .star := arrowsG
    (by intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact (h c hc).weak .star)
    (varZeroG g Δ)
  have e : (mkRecord xs h).term = .gen .star (.lam H (apps (.var 0) ((xs.weakType.weak H).terms))) := by
    change Term.gen .star (Term.lam H (Values.apply (xs.weakType.weak H) (Tm.var 0 rfl hH)).term) = _
    rw [Values.applyTerm]
    rfl
  simp only [Tm.app,Tm.spec,castTerm]
  rw [e]
  refine (Red.appL (typeBeta _ b) k.term).trans ?_
  unfold Term.tyPlug
  simp only [Term.tySub,appsTySub,Values.weakTerms,Values.weakTypeTerms,List.map_map,Function.comp_def]
  refine (beta _ _ k.term).trans ?_
  unfold Term.plug
  rw [appsSub,List.map_map]
  change Red (apps k.term (xs.terms.map _)) _
  have eq : (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>b | i+1=>.var i) |>.sub (fun | 0=>k.term | i+1=>.var i)) = id := by
    funext t
    rw [termTySubTermRen,termTySubRen,termTySubId,termSubRen,termSubId]; rfl
  simp only [Function.comp_def]
  have hm : xs.terms.map (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>b | i+1=>.var i) |>.sub (fun | 0=>k.term | i+1=>.var i)) = xs.terms := by
    rw [eq,List.map_id]
  exact (congrArg (fun ys : List Term => Red (apps k.term ys) (apps k.term xs.terms)) hm).mpr (.refl _)

def Field.revIndex {l : List Ty} {a : Ty} (j : Field l a) : Nat :=
  match j with
  | .first _ xs => xs.length
  | .next j => j.revIndex

def Field.get {l : List Ty} {a : Ty} (xs : Values g Δ Γ l) (j : Field l a) : Tm g Δ Γ a :=
  match xs,j with
  | .cons x _,.first _ _ => x
  | .cons _ xs,.next j => j.get xs

theorem constArrowsTerm (t : Tm g Δ Γ b) (as : List Ty) (h : ∀ a ∈ as, Graded g Δ a .star) :
    (constArrows t as h).term = lams as (t.term.ren (·+as.length)) := by
  induction as generalizing Γ with
  | nil => change t.term = t.term.ren id; exact (termRen_id _).symm
  | cons a as ih =>
    simp only [constArrows,Tm.lam,lams,ih,Tm.weak,Tm.rename,termRen_comp,List.length_cons]
    congr 3
    funext i; omega

theorem fieldHandlerTerm (j : Field l a) (h : ∀ b ∈ l, Graded g Δ b .star) :
    (fieldHandler (Γ:=Γ) j h).term = lams l (.var j.revIndex) := by
  induction j generalizing Γ with
  | first a as => simp [fieldHandler,Tm.lam,Tm.var,constArrowsTerm,Term.ren,Field.revIndex,lams]
  | next j ih => simp [fieldHandler,Tm.lam,ih,Field.revIndex,lams]

theorem fieldBound (j : Field l a) : j.revIndex < l.length := by
  induction j with
  | first a l => simp [Field.revIndex]
  | next j ih => simp [Field.revIndex]; omega

theorem fieldEnv (xs : Values g Δ Γ l) (j : Field l a) : env xs.terms.reverse j.revIndex = (j.get xs).term := by
  induction j with
  | first a l =>
    cases xs with
    | cons x xs =>
      simp only [Values.terms,List.reverse_cons,Field.get,Field.revIndex]
      rw [envAppendAbove _ _ _ (by simp [Values.lengthTerms]),List.length_reverse,Values.lengthTerms,Nat.sub_self]
      rfl
  | next j ih =>
    cases xs with
    | cons x xs =>
      simp only [Values.terms,List.reverse_cons,Field.get,Field.revIndex]
      apply Eq.trans (envAppendBelow _ _ _ ?_) (ih xs)
      rw [List.length_reverse,Values.lengthTerms]
      exact fieldBound j

/-- Every actual projection reduces to its corresponding field, with
arbitrary open fields and any finite roster (including repeated types). -/
theorem projectBeta (xs : Values g Δ Γ l) (j : Field l a) (h : ∀ b ∈ l, Graded g Δ b .star) :
    Red (project (mkRecord xs h) j h).term (j.get xs).term := by
  refine (recordElim xs h (fieldHandler j h) (h a j.member)).trans ?_
  rw [fieldHandlerTerm]
  refine (telescopeBeta _ _ _ (xs.lengthTerms.symm)).trans ?_
  rw [Term.sub,fieldEnv]
  exact .refl _

#print axioms recordElim
#print axioms projectBeta
end NativeLongAsk.IterativeCollapseTerms
