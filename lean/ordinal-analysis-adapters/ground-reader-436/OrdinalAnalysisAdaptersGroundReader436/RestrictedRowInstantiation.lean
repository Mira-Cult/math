import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexReject
/-! Simultaneous literal substitutions of coordinate and witness rosters
for the original arithmetic row syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh)
open PALogic.Spec.PA (Term)
open L2Logic.CodedOmega (pairFormula)
def instantiateTerm (r : PairRoster) (t : Term) : Term :=
  match r with
  | [] => t
  | (x,y)::r => (instantiateTerm r t).subst x (v y)
theorem instantiateEq (r : PairRoster) (a b : Term) :
    instantiate r (.eq a b)=.eq (instantiateTerm r a) (instantiateTerm r b) := by
  induction r with
  | nil=>rfl
  | cons p r ih=>rcases p with ⟨x,y⟩; simp [instantiate,instantiateTerm,Form.subst0,ih]
theorem instantiateMem (r : PairRoster) (a : Term) (X : Nat) :
    instantiate r (.mem a X)=.mem (instantiateTerm r a) X := by
  induction r with
  | nil=>rfl
  | cons p r ih=>rcases p with ⟨x,y⟩; simp [instantiate,instantiateTerm,Form.subst0,ih]
theorem instantiateAnd (r : PairRoster) (a b : Form) :
    instantiate r (.and a b)=.and (instantiate r a) (instantiate r b) := by
  induction r with
  | nil=>rfl
  | cons p r ih=>
    rcases p with ⟨x,y⟩
    rw [instantiate,instantiate,instantiate,ih]
    rfl
theorem instantiateEx (r : PairRoster) (x : Nat) (p : Form) (h : x∉oldNames r) :
    instantiate r (.ex0 x p)=.ex0 x (instantiate r p) := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    rcases a with ⟨u,w⟩
    simp only [oldNames,List.map_cons,List.mem_cons,not_or] at h
    rw [instantiate,instantiate,ih h.2]
    simp [Form.ex0,Form.subst0,h.1]
theorem instantiateProject (r : PairRoster) (xs : List Nat) (p : Form)
    (h : ∀ x∈xs,x∉oldNames r) : instantiate r (project xs p)=project xs (instantiate r p) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [project,instantiateEx _ _ _ (h x List.mem_cons_self),
    ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
theorem instantiateZero (r : PairRoster) : instantiateTerm r .zero=.zero := by
  induction r with
  | nil=>rfl
  | cons a r ih=>rcases a with ⟨x,y⟩; simp [instantiateTerm,Term.subst,ih]
theorem instantiateSucc (r : PairRoster) (t : Term) :
    instantiateTerm r (.succ t)=.succ (instantiateTerm r t) := by
  induction r with
  | nil=>rfl
  | cons a r ih=>rcases a with ⟨x,y⟩; simp [instantiateTerm,Term.subst,ih]
theorem instantiateAdd (r : PairRoster) (t u : Term) :
    instantiateTerm r (.add t u)=.add (instantiateTerm r t) (instantiateTerm r u) := by
  induction r with
  | nil=>rfl
  | cons a r ih=>rcases a with ⟨x,y⟩; simp [instantiateTerm,Term.subst,ih]
theorem instantiateMul (r : PairRoster) (t u : Term) :
    instantiateTerm r (.mul t u)=.mul (instantiateTerm r t) (instantiateTerm r u) := by
  induction r with
  | nil=>rfl
  | cons a r ih=>rcases a with ⟨x,y⟩; simp [instantiateTerm,Term.subst,ih]
theorem instantiatePair (r : PairRoster) (a b c : Term) :
    instantiate r (pairFormula a b c) =
      pairFormula (instantiateTerm r a) (instantiateTerm r b) (instantiateTerm r c) := by
  simp [pairFormula,instantiateEq,instantiateAdd,instantiateMul,instantiateSucc]
theorem instantiateVarFresh (r : PairRoster) (x : Nat) (h : x∉oldNames r) :
    instantiateTerm r (v x)=v x := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    rcases a with ⟨u,w⟩
    simp only [oldNames,List.map_cons,List.mem_cons,not_or] at h
    simp [instantiateTerm,Term.subst,v,ih h.2,h.1]

theorem instantiateVarHit (r : PairRoster) (x y : Nat)
    (h : (x,y)∈r) (unique : (oldNames r).Nodup)
    (good : ∀ a∈oldNames r,a∉newNames r) : instantiateTerm r (v x)=v y := by
  induction r with
  | nil=>contradiction
  | cons a r ih=>
    rcases a with ⟨u,w⟩
    have hu := List.nodup_cons.mp unique
    rcases List.mem_cons.mp h with e|e
    · have ex : x=u := congrArg Prod.fst e
      have ey : y=w := congrArg Prod.snd e
      subst x; subst y
      simp [instantiateTerm,instantiateVarFresh _ _ hu.1,Term.subst,v]
    · have h' := ih e hu.2 (fun a ha hb=>good a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
      have ne : y≠u := by
        intro q; subst y
        exact good u List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,u),e,rfl⟩))
      simp [instantiateTerm,h',Term.subst,v,ne]

def coordRoster : Nat→Nat→Nat→PairRoster
  | 0,j,k=>[(coord j,coord k)]
  | n+1,j,k=>(coord j,coord k)::coordRoster n (j+1) (k+1)
def auxRoster : Nat→Nat→Nat→PairRoster
  | 0,_,_=>[]
  | n+1,j,k=>(aux j,aux k)::auxRoster n (j+1) (k+1)
theorem coordOld (n j k : Nat) : oldNames (coordRoster n j k)=coords n j := by
  induction n generalizing j k <;> simp_all [coordRoster,oldNames,coords]
theorem coordNew (n j k : Nat) : newNames (coordRoster n j k)=coords n k := by
  induction n generalizing j k <;> simp_all [coordRoster,newNames,coords]
theorem auxOld (n j k : Nat) : oldNames (auxRoster n j k)=auxs n j := by
  induction n generalizing j k <;> simp_all [auxRoster,oldNames,auxs]
theorem auxNew (n j k : Nat) : newNames (auxRoster n j k)=auxs n k := by
  induction n generalizing j k <;> simp_all [auxRoster,newNames,auxs]
theorem coordHit (n j k i : Nat) (h : i≤n) :
    (coord (j+i),coord (k+i)) ∈ coordRoster n j k := by
  induction n generalizing j k i with
  | zero=>
    have e : i=0 := by omega
    subst i
    simp [coordRoster]
  | succ n ih=>
    cases i with
    | zero=>simp [coordRoster]
    | succ i=>apply List.mem_cons_of_mem; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) (k+1) i (by omega)
theorem auxHit (n j k i : Nat) (h : i<n) :
    (aux (j+i),aux (k+i)) ∈ auxRoster n j k := by
  induction n generalizing j k i with
  | zero=>omega
  | succ n ih=>
    cases i with
    | zero=>simp [auxRoster]
    | succ i=>apply List.mem_cons_of_mem; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) (k+1) i (by omega)
theorem auxNodup (n j : Nat) : (auxs n j).Nodup := by
  induction n generalizing j with
  | zero=>simp [auxs]
  | succ n ih=>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _⟩
    intro h; obtain ⟨i,_,e⟩:=auxsMem.mp h; simp [aux] at e; omega
theorem coordDisjoint (n j k : Nat) (h : j+n<k) :
    ∀ x∈oldNames (coordRoster n j k),x∉newNames (coordRoster n j k) := by
  rw [coordOld,coordNew]
  intro x a b
  obtain ⟨i,hi,e⟩:=coordsMem.mp a
  obtain ⟨l,hl,f⟩:=coordsMem.mp b
  simp [coord] at e f; omega
theorem auxDisjoint (n j k : Nat) (h : j+n<k) :
    ∀ x∈oldNames (auxRoster n j k),x∉newNames (auxRoster n j k) := by
  rw [auxOld,auxNew]
  intro x a b
  obtain ⟨i,hi,e⟩:=auxsMem.mp a
  obtain ⟨l,hl,f⟩:=auxsMem.mp b
  simp [aux] at e f; omega
theorem coordAuxDistinct (n m j k x : Nat) (h : x∈coords n j) : x∉auxs m k := by
  intro g
  obtain ⟨i,_,e⟩:=coordsMem.mp h
  obtain ⟨l,_,f⟩:=auxsMem.mp g
  simp [coord,aux] at e f; omega
#print axioms instantiateVarHit
#print axioms coordDisjoint
end L2Logic.RCA0.Least.TupleRows
