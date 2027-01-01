import OrdinalAnalysisAdaptersGroundReader436.TupleMinimum
import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairUnique
import L2Logic.RCA0NumberRenaming
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTraceArithmetic
/-! Actual prenex source rows for finite recursive Cantor tuples. This
part contains no appeal to host well-foundedness or proof enumeration. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open PALogic.Spec.PA (Term)
open PALogic.PAControls (term_subst_of_not_mem)
open L2Logic.ACA0.Context (safeNumZero)
open L2Logic.RCA0.Least (project)
open Ground.Tuple.Edge.TraceArithmetic (assumeF obtainEx)
abbrev v := Term.var
variable {Γ : List Form}

theorem projectAppend (xs ys : List Nat) (p : Form) :
    project (xs++ys) p = project xs (project ys p) := by
  induction xs <;> simp_all [project]

theorem projectBinds {x : Nat} {xs : List Nat} (h : x∈xs) (p : Form) :
    x∉(project xs p).freeNumVars := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h'
    · simp [project,Form.ex0,Form.freeNumVars]
    · simp [project,Form.ex0,Form.freeNumVars,ih h']

theorem projectFresh {x : Nat} (xs : List Nat) {p : Form} (h : x∉p.freeNumVars) :
    x∉(project xs p).freeNumVars := by
  induction xs <;> simp_all [project,Form.ex0,Form.freeNumVars]

theorem projectIntro (xs : List Nat) {p : Form} (d : D Γ p) : D Γ (project xs p) := by
  induction xs with
  | nil => exact d
  | cons x xs ih => exact ex0Self x ih

private theorem exMap {p q : Form} (x : Nat) (h : D [] (.imp p q)) :
    D [] (.imp (.ex0 x p) (.ex0 x q)) :=
  ((under []).contrapos (Derives.mp (.ax (.all0Dist x (.neg q) (.neg p)) trivial trivial)
    (.gen0 x ((under []).contrapos h))))

theorem projectMap (xs : List Nat) {p q : Form} (d : D [] (.imp p q)) :
    D [] (.imp (project xs p) (project xs q)) := by
  induction xs with
  | nil => exact d
  | cons x xs ih => exact exMap x ih

private theorem exComm (x y : Nat) (p : Form) (_ne : x≠y) :
    D [] (.imp (.ex0 x (.ex0 y p)) (.ex0 y (.ex0 x p))) := by
  apply assumeF
  intro d
  apply obtainEx d (by simp [Form.ex0,Form.freeNumVars]) (by simp [Form.ex0,Form.freeNumVars,_ne])
  intro e
  apply obtainEx e (by simp [Form.ex0,Form.freeNumVars,Ne.symm _ne]) (by simp [Form.ex0,Form.freeNumVars])
  intro row
  exact ex0Self y (ex0Self x row)

/-- Existential permutation of one distinct name past a fixed finite prefix. -/
theorem moveEx (xs : List Nat) (t : Nat) (p : Form) (fresh : t∉xs) :
    D [] (.imp (.ex0 t (project xs p)) (project xs (.ex0 t p))) := by
  induction xs with
  | nil => exact hilbert.imp_id _
  | cons x xs ih =>
    have ne : t≠x := fun e=>fresh (by simp [e])
    have hf : t∉xs := fun e=>fresh (by simp [e])
    exact hilbert.imp_syl (exComm t x (project xs p) ne) (exMap x (ih hf))

private theorem andEx (x : Nat) (a p : Form) (fresh : x∉a.freeNumVars) :
    D [] (.imp (.and a (.ex0 x p)) (.ex0 x (.and a p))) := by
  apply assumeF
  intro h
  apply obtainEx (right h) (by simp [Form.and,Form.ex0,Form.freeNumVars,fresh])
    (by simp [Form.ex0,Form.freeNumVars])
  intro q
  exact ex0Self x (pair (more _ (left h)) q)

/-- A row's fixed cell can be distributed through all later coordinate
witnesses, without a new comprehension or induction axiom. -/
theorem andProject (xs : List Nat) (a p : Form)
    (fresh : ∀ x∈xs,x∉a.freeNumVars) :
    D [] (.imp (.and a (project xs p)) (project xs (.and a p))) := by
  induction xs with
  | nil => exact hilbert.imp_id _
  | cons x xs ih =>
    exact hilbert.imp_syl (andEx x a (project xs p) (fresh x List.mem_cons_self))
      (exMap x (ih (fun y hy=>fresh y (List.mem_cons_of_mem _ hy))))

/-- All actual coordinate variables are even and all auxiliary code
variables odd, and both are above the reserved least-witness names. -/
def coord (j : Nat) := 20+2*j
def aux (j : Nat) := 21+2*j
def coords (n j : Nat) : List Nat :=
  match n with
  | 0 => [coord j]
  | n+1 => coord j :: coords n (j+1)
def auxs (n j : Nat) : List Nat :=
  match n with
  | 0 => []
  | n+1 => aux j :: auxs n (j+1)

theorem coordsMem {n j x : Nat} :
    x∈coords n j ↔ ∃ i, i≤n ∧ x=coord (j+i) := by
  induction n generalizing j with
  | zero => simp [coords]
  | succ n ih =>
    simp only [coords,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,e⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [e,show j+1+i=j+(i+1) from by omega]⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => exact Or.inl (by simpa using e)
      | succ i => exact Or.inr ⟨i,by omega,by rw [e,show j+(i+1)=j+1+i from by omega]⟩

theorem auxsMem {n j x : Nat} :
    x∈auxs n j ↔ ∃ i, i<n ∧ x=aux (j+i) := by
  induction n generalizing j with
  | zero => simp [auxs]
  | succ n ih =>
    simp only [auxs,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,e⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [e,show j+1+i=j+(i+1) from by omega]⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => exact Or.inl (by simpa using e)
      | succ i => exact Or.inr ⟨i,by omega,by rw [e,show j+(i+1)=j+1+i from by omega]⟩

theorem coordNodup (n j : Nat) : (coords n j).Nodup := by
  induction n generalizing j with
  | zero => simp [coords]
  | succ n ih =>
    apply List.Nodup.cons _ (ih (j+1))
    intro h
    obtain ⟨i,_,e⟩ := coordsMem.mp h
    simp [coord] at e
    omega

/-- QF chain of exact pair relations; the final coordinate is the
remaining code. The quantifier roster is separate. -/
def body (n j : Nat) (t : Term) : Form :=
  match n with
  | 0 => .eq (v (coord j)) t
  | n+1 => .and (pairFormula (v (coord j)) (v (aux j)) t)
      (body n (j+1) (v (aux j)))

def decoded (n j : Nat) (t : Term) := project (auxs n j) (body n j t)
def totalFormula (n j : Nat) (t : Term) := project (coords n j) (decoded n j t)

theorem bodyBounded (n j : Nat) (t : Term) : L2Logic.RCA0.Bounded (body n j t) := by
  induction n generalizing j t with
  | zero => trivial
  | succ n ih => exact ⟨trivial,ih _ _⟩

private def swap (a b n : Nat) := if n=a then b else if n=b then a else n
private theorem swapInv (a b n : Nat) : swap a b (swap a b n) = n := by
  by_cases h : a=b
  · subst b; simp [swap]; split <;> simp_all
  · by_cases j : n=a <;> by_cases k : n=b <;> simp [swap,j,k,h,Ne.symm h] at *
private theorem swapInject (a b : Nat) : Function.Injective (swap a b) :=
  fun x y e=>by simpa only [swapInv] using congrArg (swap a b) e

private def frame (j x : Nat) := swap 6 (coord j) (swap 7 (aux j) x)
private theorem frameInject (j : Nat) : Function.Injective (frame j) :=
  (swapInject _ _).comp (swapInject _ _)

private theorem pairWitness (j : Nat) (t : Term)
    (hc : coord j∉t.vars) (ht : aux j∉t.vars) :
    D [] (.ex0 (aux j) (.ex0 (coord j) (pairFormula (v (coord j)) (v (aux j)) t))) := by
  have renamed := L2Logic.RCA0.Rename.derives (frame j) (frameInject j)
    L2Logic.RCA0.Least.Decode.total
  have eq : L2Logic.NumberRenaming.form (frame j)
    (.all0 8 (.ex0 7 (.ex0 6 (pairFormula (v 6) (v 7) (v 8))))) =
      .all0 8 (.ex0 (aux j) (.ex0 (coord j) (pairFormula (v (coord j)) (v (aux j)) (v 8)))) := by
    have a : coord j≠6 ∧ coord j≠7 ∧ coord j≠8 ∧ aux j≠6 ∧ aux j≠7 ∧ aux j≠8 ∧ coord j≠aux j := by
      simp [coord,aux]; omega
    simp [L2Logic.NumberRenaming.form,L2Logic.NumberRenaming.term,Form.ex0,Form.and,pairFormula,v,frame,swap,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2,
      Ne.symm a.1,Ne.symm a.2.1,Ne.symm a.2.2.1,Ne.symm a.2.2.2.1,Ne.symm a.2.2.2.2.1,Ne.symm a.2.2.2.2.2.1,Ne.symm a.2.2.2.2.2.2]
  change Derives false (L2Logic.NumberRenaming.form (frame j)
    (.all0 8 (.ex0 7 (.ex0 6 (pairFormula (v 6) (v 7) (v 8)))))) at renamed
  rw [eq] at renamed
  have s : SafeSubst0 8 t (.ex0 (aux j) (.ex0 (coord j) (pairFormula (v (coord j)) (v (aux j)) (v 8)))) := by
    simp [Form.ex0,Form.and,pairFormula,SafeSubst0,hc,ht]
  have e : D [] ((Form.ex0 (aux j) (.ex0 (coord j) (pairFormula (v (coord j)) (v (aux j)) (v 8)))).subst0 8 t) :=
    all0Elim (lift renamed) t s
  have a : aux j≠8 ∧ coord j≠8 := by simp [aux,coord]; omega
  simpa [Form.ex0,Form.and,Form.subst0,pairFormula,Term.subst,v,a.1,a.2,Ne.symm a.1,Ne.symm a.2] using e

/-- Literal prenex arithmetic existence of the actual recursively
decoded finite tuple, with all chosen coordinate and auxiliary names
fresh for the supplied input term. -/
theorem total (n j : Nat) (t : Term)
    (fresh : ∀ x∈coords n j++auxs n j,x∉t.vars) : D [] (totalFormula n j t) := by
  induction n generalizing j t with
  | zero =>
    have hc : coord j∉t.vars := fresh _ (by simp [coords,auxs])
    change D [] (.ex0 (coord j) (.eq (v (coord j)) t))
    apply ex0Intro (s:=t) (p:=.eq (v (coord j)) t) (x:=coord j) (by trivial)
    simpa [Form.subst0,Term.subst,v,term_subst_of_not_mem _ _ _ hc] using (eqRefl (Γ:=[]) t)
  | succ n ih =>
    let c := coord j
    let a := aux j
    let cs := coords n (j+1)
    let as' := auxs n (j+1)
    let cell := pairFormula (v c) (v a) t
    let tail := body n (j+1) (v a)
    let Q := totalFormula (n+1) j t
    have hc : c∉t.vars := fresh c (by simp [coords,c])
    have ha : a∉t.vars := fresh a (by simp [auxs,a])
    have names (x : Nat) (h : x∈cs++as') : x≠c ∧ x≠a := by
      rcases List.mem_append.mp h with h|h
      · obtain ⟨i,_,e⟩ := coordsMem.mp h
        simp only [c,a,e,coord,aux]
        omega
      · obtain ⟨i,_,e⟩ := auxsMem.mp h
        simp only [c,a,e,coord,aux]
        omega
    have ft (x : Nat) (h : x∈cs++as') : x∉t.vars := by
      apply fresh
      rcases List.mem_append.mp h with h|h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have qFreshC : c∉Q.freeNumVars := by
      unfold Q totalFormula decoded
      rw [←projectAppend]
      exact projectBinds (by simp [coords,auxs,c]) _
    have qFreshA : a∉Q.freeNumVars := by
      unfold Q totalFormula decoded
      rw [←projectAppend]
      exact projectBinds (by simp [coords,auxs,a]) _
    have row : D [] (.ex0 a (.ex0 c cell)) := pairWitness j t hc ha
    change D [] Q
    apply obtainEx row (by simp) qFreshA
    intro e
    apply obtainEx e (by simp [Form.ex0,Form.freeNumVars]) qFreshC
    intro h
    have tailRec : D [] (project cs (project as' tail)) := ih (j+1) (v a) (by
      intro x hx
      exact by simpa [Term.vars,v] using (names x hx).2)
    have together : D [Form.ex0 c cell,cell] (project (cs++as') (.and cell tail)) := by
      apply mp (lift (andProject (cs++as') cell tail (by
        intro x hx
        obtain ⟨nc,na⟩ := names x hx
        have nt := ft x hx
        simp [cell,pairFormula,Form.freeNumVars,Term.vars,v,nc,na,nt])))
      apply pair h
      rw [projectAppend]
      exact lift tailRec
    rw [projectAppend] at together
    have moved := mp (lift (moveEx cs a (project as' (.and cell tail)) (fun bad=>(names a (List.mem_append_left _ bad)).2 rfl))) (ex0Self a together)
    exact ex0Self c moved

#print axioms total
end L2Logic.RCA0.Least.TupleRows
