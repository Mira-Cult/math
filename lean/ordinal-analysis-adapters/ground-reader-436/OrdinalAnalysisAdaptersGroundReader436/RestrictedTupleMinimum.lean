import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleRows
/-! Every total source graph has a lexicographically least row of any
finite number of exact Cantor-decoded coordinates, in the literal
restricted RCA/WKL calculi. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega
open L2Logic.RCA0.Least (project lexMinimum lexLeast Fresh renameBound)
open L2Logic.ACA0.Context (safeNumZero substNumFresh boundNums)
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (assumeF obtainEx)

theorem projectFree (xs : List Nat) (p : Form) (x : Nat) :
    x∈(project xs p).freeNumVars ↔ x∈p.freeNumVars ∧ x∉xs := by
  induction xs with
  | nil => simp [project]
  | cons y ys ih =>
    simp [project,Form.ex0,Form.freeNumVars,ih,not_or]
    tauto

theorem projectBoundNames (xs : List Nat) (p : Form) :
    boundNums (project xs p) = xs++boundNums p := by
  induction xs <;> simp_all [project,Form.ex0,boundNums]

theorem projectSubst (xs : List Nat) (p : Form) (x : Nat) (t : Term) (h : x∉xs) :
    (project xs p).subst0 x t = project xs (p.subst0 x t) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have ne : y≠x := fun e=>h (by simp [e])
    have h' : x∉ys := fun m=>h (by simp [m])
    simp [project,Form.ex0,Form.subst0,ne,ih h']

theorem bodyFresh (n j : Nat) (t : Term) (x : Nat)
    (ht : x∉t.vars) (hc : x∉coords n j) (ha : x∉auxs n j) :
    x∉(body n j t).freeNumVars := by
  induction n generalizing j t with
  | zero =>
    have ne : x≠coord j := fun h=>hc (by simp [coords,h])
    simp [body,Form.freeNumVars,Term.vars,v,ne,ht]
  | succ n ih =>
    have nc : x≠coord j := fun h=>hc (by simp [coords,h])
    have na : x≠aux j := fun h=>ha (by simp [auxs,h])
    have hc' : x∉coords n (j+1) := fun m=>hc (by simp [coords,m])
    have ha' : x∉auxs n (j+1) := fun m=>ha (by simp [auxs,m])
    have tail := ih _ (v (aux j)) (by simpa [Term.vars,v] using na) hc' ha'
    simp [body,Form.and,Form.freeNumVars,pairFormula,Term.vars,v,nc,na,ht,tail]

theorem bodyNoBind (n j : Nat) (t : Term) : boundNums (body n j t)=[] := by
  induction n generalizing j t <;> simp_all [body,Form.and,boundNums,pairFormula]

theorem bodySubstBounded (n j : Nat) (t : Term) (x : Nat) (u : Term) :
    L2Logic.RCA0.Bounded ((body n j t).subst0 x u) := by
  induction n generalizing j t with
  | zero => trivial
  | succ n ih => exact ⟨trivial,ih _ _⟩

def record (i : Term) := Form.and (pairFormula i (v 8) (v 3)) (.mem (v 3) 0)
def matrix (n j : Nat) (i : Term) := Form.and (record i) (body n j (v 8))
def row (n j : Nat) := Form.ex0 8 (.ex0 0 (.ex0 3 (project (auxs n j) (matrix n j (v 0)))))

theorem matrixNoBind (n j : Nat) : boundNums (matrix n j (v 0))=[] := by
  simp [matrix,record,Form.and,pairFormula,boundNums,bodyNoBind]

private theorem rowMatrixFresh (n j x : Nat) (h0 : x≠0) (h3 : x≠3) (h8 : x≠8)
    (hc : x∉coords n j) (ha : x∉auxs n j) : x∉(matrix n j (v 0)).freeNumVars := by
  have b := bodyFresh n j (v 8) x (by simpa [Term.vars,v] using h8) hc ha
  simp [matrix,record,Form.and,Form.freeNumVars,pairFormula,Term.vars,v,h0,h3,h8,b]

private theorem rowFresh (n j : Nat) : Fresh (row n j) := by
  constructor
  · intro x h
    have hn : x=2 ∨ x=4 ∨ x=5 := by simpa using h
    have hc : x∉coords n j := by
      intro m; obtain ⟨i,_,e⟩ := coordsMem.mp m; simp [coord] at e; omega
    have ha : x∉auxs n j := by
      intro m; obtain ⟨i,_,e⟩ := auxsMem.mp m; simp [aux] at e; omega
    have fm := rowMatrixFresh n j x (by omega) (by omega) (by omega) hc ha
    simp [row,Form.ex0,Form.freeNumVars,projectFree,fm]
  · intro x h
    have hn : x=1 ∨ x=2 ∨ x=4 ∨ x=5 := by simpa using h
    have ha : x∉auxs n j := by
      intro m; obtain ⟨i,_,e⟩ := auxsMem.mp m; simp [aux] at e; omega
    simp [row,Form.ex0,boundNums,projectBoundNames,matrixNoBind,ha,
      show x≠8 from by omega,show x≠0 from by omega,show x≠3 from by omega]

private theorem oneFresh (n j : Nat) : 1∉(row n j).freeNumVars := by
  have hc : 1∉coords n j := by intro m; obtain ⟨i,_,e⟩ := coordsMem.mp m; simp [coord] at e; omega
  have ha : 1∉auxs n j := by intro m; obtain ⟨i,_,e⟩ := auxsMem.mp m; simp [aux] at e; omega
  have fm := rowMatrixFresh n j 1 (by decide) (by decide) (by decide) hc ha
  simp [row,Form.ex0,Form.freeNumVars,projectFree,fm]

private theorem projectSigma (xs : List Nat) (p : Form)
    (q : L2Logic.RCA0.Bounded p) : L2Logic.RCA0.SigmaOne (project xs p) := by
  induction xs with
  | nil => unfold project; fun_induction L2Logic.RCA0.SigmaOne p <;> simp_all [L2Logic.RCA0.SigmaOne]
  | cons x xs ih => exact Or.inr ih

private theorem coordinateReady (n j x : Nat) (h : x∈coords n j) :
    5<x ∧ x∉boundNums (row n j) ∧ L2Logic.RCA0.SigmaOne ((row n j).subst0 x (v 1)) := by
  obtain ⟨i,hi,e⟩ := coordsMem.mp h
  have big : 20≤x := by simp [coord] at e; omega
  have ha : x∉auxs n j := by
    intro m
    obtain ⟨k,_,f⟩ := auxsMem.mp m
    simp [coord,aux] at e f
    omega
  refine ⟨by omega,?_,?_⟩
  · simp [row,Form.ex0,boundNums,projectBoundNames,matrixNoBind,ha,
      show x≠8 from by omega,show x≠0 from by omega,show x≠3 from by omega]
  · unfold row
    simp only [Form.ex0,Form.subst0,show 8≠x from by omega,show 0≠x from by omega,show 3≠x from by omega,ite_false]
    change L2Logic.RCA0.SigmaOne (Form.ex0 8 (Form.ex0 0 (Form.ex0 3 ((project (auxs n j) (matrix n j (v 0))).subst0 x (v 1)))))
    rw [projectSubst _ _ _ _ ha]
    exact Or.inr (Or.inr (Or.inr (projectSigma _ _ ⟨⟨trivial,trivial⟩,bodySubstBounded n j (v 8) x (v 1)⟩)))

private theorem rowSubstZero (n j : Nat) :
    (project (auxs n j) (matrix n j (v 0))).subst0 0 .zero =
      project (auxs n j) (matrix n j .zero) := by
  have ha : 0∉auxs n j := by intro m; obtain ⟨i,_,e⟩:=auxsMem.mp m; simp [aux] at e; omega
  have hc : 0∉coords n j := by intro m; obtain ⟨i,_,e⟩:=coordsMem.mp m; simp [coord] at e; omega
  have bf := bodyFresh n j (v 8) 0 (by decide) hc ha
  rw [projectSubst _ _ _ _ ha]
  simp [matrix,record,Form.and,Form.subst0,pairFormula,Term.subst,v,substNumFresh _ _ _ bf]

/-- Under the literal total-graph premise, there is an actual tuple row
with its original code/index and all arithmetic pair-chain witnesses. -/
theorem rowHit (n j : Nat) : D [totalGraph] (project (coords n j) (row n j)) := by
  have tg : D [totalGraph] (.all0 0 (.ex0 1 (g 0 1))) := hyp List.mem_cons_self
  have start := all0Elim tg .zero (safeNumZero _ _)
  have e8 : D [totalGraph] (.ex0 8 (graphMember 0 3 .zero (v 8))) :=
    renameBound (x:=1) (y:=8) (by decide) (by decide) (by decide) (by decide) start
  have none8 : 8∉(row n j).freeNumVars := by simp [row,Form.ex0,Form.freeNumVars]
  have none3 : 3∉(row n j).freeNumVars := by simp [row,Form.ex0,Form.freeNumVars]
  apply obtainEx e8 (by decide) (projectFresh _ none8)
  intro e
  apply obtainEx e (by decide) (projectFresh _ none3)
  intro rec
  let cs := coords n j
  let as' := auxs n j
  have high (x : Nat) (h : x∈cs++as') : 20≤x := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,e⟩ := coordsMem.mp h
      simp [coord] at e; omega
    · obtain ⟨i,_,e⟩ := auxsMem.mp h
      simp [aux] at e; omega
  have totalRow := TupleRows.total n j (v 8) (by
    intro x hx
    have h := high x hx
    simp [Term.vars,v,show x≠8 from by omega])
  let Δ := [totalGraph,graphMember 0 3 .zero (v 8),record .zero]
  have hrec : D Δ (record .zero) := rec
  have proj : D Δ (project (cs++as') (matrix n j .zero)) := by
    apply mp (lift (andProject (cs++as') (record .zero) (body n j (v 8)) (by
      intro x hx
      have h := high x hx
      simp [record,Form.and,pairFormula,Form.freeNumVars,Term.vars,v,
        show x≠3 from by omega,show x≠8 from by omega])))
    apply pair hrec
    rw [projectAppend]
    exact lift totalRow
  rw [projectAppend] at proj
  have insert : D [] (.imp (project as' (matrix n j .zero)) (row n j)) := by
    apply assumeF
    intro bodyD
    apply ex0Self 8
    apply ex0Intro (s:=.zero) (safeNumZero _ _)
    simp only [Form.ex0,Form.subst0,show 3≠0 from by decide,ite_false]
    rw [rowSubstZero n j]
    exact ex0Self 3 bodyD
  exact mp (lift (projectMap cs insert)) proj

theorem rowMinimum (n j : Nat) :
    Derives false (.imp totalGraph (lexMinimum (coords n j) (row n j))) :=
  hilbert.imp_syl (introImp (Γ:=[]) (rowHit n j))
    (lexLeast (rowFresh n j) (oneFresh n j) (coordNodup n j) (coordinateReady n j))

#print axioms rowHit
#print axioms rowMinimum
end L2Logic.RCA0.Least.TupleRows
