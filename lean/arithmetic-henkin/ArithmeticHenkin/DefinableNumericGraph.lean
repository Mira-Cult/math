import ArithmeticHenkin.DefinableLogicalDiagram

/-! The canonical PA graph evaluator is definable on the original
arithmetic carrier. Here the existing graph compiler is read at
arbitrary tuples, using capture-free fresh names, not replaced by
an unverified evaluator or an externally standard graph. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge
variable {M : Type} {A : Arithmetic M} {P Q : M→Prop}

def prefixAssign {k : Nat} (a : NEnv M) (xs : Fin k→M) (j : Nat) : M :=
  if h:j<k then xs ⟨j,h⟩ else a j

theorem prefixInside {k : Nat} (a : NEnv M) (xs : Fin k→M) (j : Fin k) :
    prefixAssign a xs j.val=xs j := by simp [prefixAssign,j.isLt]

theorem prefixOutside {k : Nat} (a : NEnv M) (xs : Fin k→M) {j : Nat} (h : k≤j) :
    prefixAssign a xs j=a j :=
  by
    have hn : ¬j<k := by omega
    simp [prefixAssign,hn]

theorem prefixLast {k : Nat} (a : NEnv M) (xs : Fin (k+1)→M) :
    prefixAssign a xs=upd (prefixAssign a (fun i : Fin k=>xs i.castSucc)) k (xs (Fin.last k)) := by
  funext j
  by_cases h:j=k
  · subst j
    simp [prefixAssign,upd,Fin.last]
  · by_cases hlt:j<k
    · simp [prefixAssign,upd,h,hlt,show j<k+1 by omega]
    · simp [prefixAssign,upd,h,hlt,show ¬j<k+1 by omega]

theorem holdsPrefixFresh (f : Form) (a : NEnv M) (s : SEnv A P Q)
    {k : Nat} (xs : Fin k→M) (hf : ∀ j,j<k→j∉f.freeNumVars) :
    holds A f (prefixAssign a xs) s ↔ holds A f a s := by
  induction k with
  | zero =>
    have h : prefixAssign a xs=a := funext (fun j=>prefixOutside a xs (Nat.zero_le j))
    rw [h]
  | succ k ih =>
    rw [prefixLast,holds_update0_of_not_mem A f k _ (hf k (Nat.lt_succ_self _))]
    exact ih _ (fun j hj=>hf j (Nat.lt_trans hj (Nat.lt_succ_self _)))

/-- Congruence of the literal compiled graph in any arithmetic
valuation, using only already checked object derivations. -/
theorem graphValuesCongr (H : PAWithPredicates A P Q) {k : Nat}
    (p : PR k) (ts us : Fin k→Term) (t u : Term) (a : NEnv M) (s : SEnv A P Q)
    (ha : ∀ i, termEval A a (ts i)=termEval A a (us i))
    (hu : termEval A a t=termEval A a u) :
    holds A (graph p ts t) a s ↔ holds A (graph p us u) a s := by
  have direction (ts us : Fin k→Term) (t u : Term)
      (ha : ∀ i,termEval A a (ts i)=termEval A a (us i))
      (hu : termEval A a t=termEval A a u) (h : holds A (graph p ts t) a s) :
      holds A (graph p us u) a s := by
    let Γ := graph p ts t :: Form.eq t u :: List.ofFn (fun i=>Form.eq (ts i) (us i))
    have dh : D (fun _=>False) Γ (graph p us u) := by
      apply graphEqOutput p us (a:=t) (b:=u) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      apply graphEqArgs p ts us t
      · intro i
        exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
      · exact hyp List.mem_cons_self
    apply contextSound H (fun _ e=>False.elim e) dh a s
    intro q hq
    rcases List.mem_cons.mp hq with e|hq
    · subst q;exact h
    · rcases List.mem_cons.mp hq with e|hq
      · subst q;exact hu
      · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
        exact ha i
  exact ⟨direction ts us t u ha hu,direction us ts u t (fun i=>(ha i).symm) hu.symm⟩

noncomputable section
variable (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : ∀ (v : M) (F : List Nat),∃ i,i∉F ∧ a i=v)

def tupleGraph {k : Nat} (p : PR k) : Form :=
  graph p (fun i=>.var i.succ.val) (.var 0)

theorem tupleGraphRead {k : Nat} (p : PR k) (xs : Fin (k+1)→M) :
    holds A (tupleGraph p) (prefixAssign a xs) s ↔
      numericEval H a s na p (fun i=>xs i.succ)=xs 0 := by
  let ts : Fin k→Term := fun i=>.var i.succ.val
  let t : Term := .var 0
  let us : Fin k→Term := fun i=>.var (nameAbove a na (xs i.succ) (k+1))
  let u : Term := .var (nameAbove a na (xs 0) (k+1))
  have ha (i : Fin k) : termEval A (prefixAssign a xs) (ts i)=termEval A (prefixAssign a xs) (us i) := by
    change prefixAssign a xs i.succ.val=prefixAssign a xs (nameAbove a na (xs i.succ) (k+1))
    rw [prefixInside,prefixOutside a xs (nameAboveIndex a na _ _),nameAboveValue a na]
  have hu : termEval A (prefixAssign a xs) t=termEval A (prefixAssign a xs) u := by
    change prefixAssign a xs 0=prefixAssign a xs (nameAbove a na (xs 0) (k+1))
    have he := prefixInside a xs (0 : Fin (k+1))
    change prefixAssign a xs 0=xs 0 at he
    rw [he,prefixOutside a xs (nameAboveIndex a na _ _),nameAboveValue a na]
  have hf : ∀ j,j<k+1→j∉(graph p us u).freeNumVars := by
    intro j hj
    apply graphFreeFresh (compileScope p)
    · intro i h
      have hne : j≠nameAbove a na (xs i.succ) (k+1) := by
        have hi := nameAboveIndex a na (xs i.succ) (k+1)
        omega
      simp [us,Term.vars,hne] at h
    · intro h
      have hne : j≠nameAbove a na (xs 0) (k+1) := by
        have hi := nameAboveIndex a na (xs 0) (k+1)
        omega
      simp [u,Term.vars,hne] at h
  have e := (graphValuesCongr H p ts us t u (prefixAssign a xs) s ha hu).trans
    (holdsPrefixFresh (graph p us u) a s xs hf)
  refine e.trans ?_
  have ht : termEval A a u=xs 0 := nameAboveValue a na _ _
  have hs : (fun i=>termEval A a (us i))=fun i=>xs i.succ := funext (fun i=>nameAboveValue a na _ _)
  rw [←hs,←ht]
  exact (numericEvalGraph H a s na p us u).symm

/-- Literal arithmetic definition of the transported graph. -/
theorem numericEvalDef {k : Nat} (p : PR k) :
    Def A P Q (k+1) (fun xs=>xs 0=numericEval H a s na p (fun i=>xs i.succ)) := by
  let es (j : Nat) : Expr M (k+1) := if h:j<k+1 then .at ⟨j,h⟩ else .constant (a j)
  have hArith : IsArith (tupleGraph p) := L2Logic.CodedOmega.Arithmetic.ofPA_arith _
  have hd := arithDef A P Q (tupleGraph p) hArith es s
  have e : (fun xs=>holds A (tupleGraph p) (fun j=>(es j).eval A xs) s)=
      (fun xs=>xs 0=numericEval H a s na p (fun i=>xs i.succ)) := by
    funext xs
    apply propext
    have he : (fun j=>(es j).eval A xs)=prefixAssign a xs := by
      funext j
      by_cases hj:j<k+1 <;> simp [es,prefixAssign,hj,Expr.eval]
    rw [he,tupleGraphRead H a s na]
    exact eq_comm
  exact e ▸ hd

#print axioms graphValuesCongr
#print axioms numericEvalDef
end
end L2Logic.ACA0.DefinableSets
