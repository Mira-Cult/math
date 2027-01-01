import OrdinalAnalysisAdaptersGroundReader436.RestrictedRowInstantiation
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleCompare
/-! Exact source row substitution and independently quantified
coordinate/auxiliary witness blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.CodedOmega (pairFormula)
open L2Logic.RCA0.Least (project)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh safeVarOfNoBind safeNumSuccSelf)
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge (earlier)
def mixed : Nat→Nat→Nat→Term→Form
  | 0,c,_,t=>.eq (v (coord c)) t
  | n+1,c,a,t=>.and (pairFormula (v (coord c)) (v (aux a)) t)
      (mixed n (c+1) (a+1) (v (aux a)))
theorem mixedSame (n j : Nat) (t : Term) : mixed n j j t=body n j t := by
  induction n generalizing j t <;> simp_all [mixed,body]
theorem mixedNoBind (n c a : Nat) (t : Term) : boundNums (mixed n c a t)=[] := by
  induction n generalizing c a t <;> simp_all [mixed,boundNums,pairFormula,Form.and]
theorem mixedMap (r : PairRoster) (n c a c' a' : Nat) (t : Term)
    (hc : ∀ i≤n,instantiateTerm r (v (coord (c+i)))=v (coord (c'+i)))
    (ha : ∀ i<n,instantiateTerm r (v (aux (a+i)))=v (aux (a'+i))) :
    instantiate r (mixed n c a t)=mixed n c' a' (instantiateTerm r t) := by
  induction n generalizing c a c' a' t with
  | zero=>simpa [mixed,instantiateEq] using hc 0 (by decide)
  | succ n ih=>
    simp only [mixed,instantiateAnd,instantiatePair]
    have c0 := hc 0 (by omega)
    have a0 := ha 0 (by omega)
    simp only [Nat.add_zero] at c0 a0
    rw [c0,a0,ih (c+1) (a+1) (c'+1) (a'+1) (v (aux a)) (fun i hi=>by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hc (i+1) (by omega))
      (fun i hi=>by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ha (i+1) (by omega)),a0]
theorem mixedSubst (n c a : Nat) (t s : Term) (x : Nat) (h : x<20) :
    (mixed n c a t).subst0 x s = mixed n c a (t.subst x s) := by
  induction n generalizing c a t with
  | zero=>simp [mixed,Form.subst0,Term.subst,v,show coord c≠x by simp [coord]; omega]
  | succ n ih=>simp [mixed,Form.and,Form.subst0,pairFormula,Term.subst,v,ih,
      show coord c≠x by simp [coord]; omega,show aux a≠x by simp [aux]; omega]

theorem coordMap (n j k : Nat) (t : Term) (h : j+n<k) :
    instantiate (coordRoster n j k) (body n j t) =
      mixed n k j (instantiateTerm (coordRoster n j k) t) := by
  rw [←mixedSame]
  apply mixedMap
  · intro i hi
    exact instantiateVarHit _ _ _ (coordHit n j k i hi) (by rw [coordOld]; exact coordNodup _ _) (coordDisjoint _ _ _ h)
  · intro i hi
    apply instantiateVarFresh
    rw [coordOld]
    intro m
    exact coordAuxDistinct _ _ _ _ _ m (auxsMem.mpr ⟨i,hi,rfl⟩)
theorem auxMap (n j k : Nat) (t : Term) (h : j+n<k) :
    instantiate (auxRoster n j k) (mixed n k j t) =
      body n k (instantiateTerm (auxRoster n j k) t) := by
  rw [←mixedSame]
  apply mixedMap
  · intro i hi
    apply instantiateVarFresh
    rw [auxOld]
    exact coordAuxDistinct _ _ _ _ _ (coordsMem.mpr ⟨i,hi,rfl⟩)
  · intro i hi
    exact instantiateVarHit _ _ _ (auxHit n j k i hi) (by rw [auxOld]; exact auxNodup _ _) (auxDisjoint _ _ _ h)
theorem coordLow (n j k x : Nat) (hx : x<20) :
    instantiateTerm (coordRoster n j k) (v x)=v x := by
  apply instantiateVarFresh
  rw [coordOld]
  intro m; obtain ⟨i,_,e⟩:=coordsMem.mp m; simp [coord] at e; omega
theorem auxLow (n j k x : Nat) (hx : x<20) :
    instantiateTerm (auxRoster n j k) (v x)=v x := by
  apply instantiateVarFresh
  rw [auxOld]
  intro m; obtain ⟨i,_,e⟩:=auxsMem.mp m; simp [aux] at e; omega
theorem rowMap (n j k : Nat) (h : j+n<k) :
    instantiate (coordRoster n j k) (row n j)=
      .ex0 8 (.ex0 0 (.ex0 3 (project (auxs n j)
        (.and (record (v 0)) (mixed n k j (v 8)))))) := by
  have low (x : Nat) (hx : x<20) : x∉oldNames (coordRoster n j k) := by
    rw [coordOld]; intro m; obtain ⟨i,_,e⟩:=coordsMem.mp m; simp [coord] at e; omega
  have aH (x : Nat) (hx : x∈auxs n j) : x∉oldNames (coordRoster n j k) := by
    rw [coordOld]; intro m; exact coordAuxDistinct _ _ _ _ _ m hx
  simp only [row,instantiateEx _ 8 _ (low 8 (by decide)),instantiateEx _ 0 _ (low 0 (by decide)),
    instantiateEx _ 3 _ (low 3 (by decide)),instantiateProject _ _ _ aH,matrix,instantiateAnd,
    coordMap _ _ _ _ h,coordLow _ _ _ _ (by decide : 8<20)]
  simp [record,instantiateAnd,instantiatePair,instantiateMem,coordLow _ _ _ _ (by decide : 0<20),
    coordLow _ _ _ _ (by decide : 8<20),coordLow _ _ _ _ (by decide : 3<20)]

theorem rowBounds (n j : Nat) : boundNums (row n j)=[8,0,3]++auxs n j := by
  simp [row,Form.ex0,boundNums,projectBoundNames,matrixNoBind]
theorem rowFree (n j x : Nat) (h : x∉coords n j) : x∉(row n j).freeNumVars := by
  by_cases x8 : x=8
  · subst x; simp [row,Form.ex0,Form.freeNumVars]
  · by_cases x0 : x=0
    · subst x; simp [row,Form.ex0,Form.freeNumVars]
    · by_cases x3 : x=3
      · subst x; simp [row,Form.ex0,Form.freeNumVars]
      · by_cases xa : x∈auxs n j
        · simp [row,Form.ex0,Form.freeNumVars,projectBinds xa (matrix n j (v 0))]
        · have bf := bodyFresh n j (v 8) x (by simpa [v,Term.vars] using x8) h xa
          simp [row,Form.ex0,Form.freeNumVars,projectFree,matrix,record,pairFormula,Form.and,v,Term.vars,x8,x0,x3,bf]
theorem rosterRowGood (n j k : Nat) (h : j+n<k) :
    RosterGood (coordRoster n j k) (row n j) := by
  constructor
  · rw [coordOld]; exact coordNodup _ _
  · exact coordDisjoint _ _ _ h
  · rw [coordOld,rowBounds]
    intro x hx
    obtain ⟨i,_,e⟩:=coordsMem.mp hx
    have high : 20≤x := by simp [coord] at e; omega
    simp [show x≠8 by omega,show x≠0 by omega,show x≠3 by omega,coordAuxDistinct _ _ _ _ _ hx]
  · rw [coordNew,rowBounds]
    intro x hx
    obtain ⟨i,_,e⟩:=coordsMem.mp hx
    have high : 20≤x := by simp [coord] at e; omega
    simp [show x≠8 by omega,show x≠0 by omega,show x≠3 by omega,coordAuxDistinct _ _ _ _ _ hx]
theorem earlierMatch (n j k : Nat) : earlierR (coordRoster n j k)=Ground.Tuple.Edge.earlier n j k := by
  induction n generalizing j k with
  | zero=>simp [coordRoster,earlierR,Ground.Tuple.Edge.earlier]
  | succ n ih=>
    have nz : coordRoster n (j+1) (k+1)≠[] := by cases n <;> simp [coordRoster]
    rw [coordRoster]
    cases h : coordRoster n (j+1) (k+1) with
    | nil=>exact False.elim (nz h)
    | cons a r=>
      simp only [earlierR,Ground.Tuple.Edge.earlier]
      rw [←h,ih]
#print axioms rowMap
#print axioms rosterRowGood
end L2Logic.RCA0.Least.TupleRows
