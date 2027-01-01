import GradedClockArithmetic.ClosedOpening.Logical
import GradedClocks.ClosedOpening.Numerical.FoldVerify
import GradedClocks.ClosedOpening.Numerical.Programs
import L2Logic.PRGraphAddition

/-!
# Reading successively nested ordinary openings

Search terms · parameter elimination | first-order arithmetic projection |
finite template | universal one-set test | stored certificate | age shift

At each stage the only free set names of a test are the input table
and the payload being quantified. Reindexing at row zero preserves
the original parameter H. Fold clauses read the actual proof-table
checker, independently of that payload and of every row of the bank.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Layers
open Aperture.Bridge Aperture.Batch Aperture.Code
open L2Logic L2Logic.Arithmetized L2Logic.ACA0.Context
open L2Logic.Arithmetized.Relation
open L2Logic.Pi11CA0.Tests (Layer)
open PALogic.Spec.PA (Term)
open Logical

variable {m n d : Nat} {Θ : L2.Form → Prop} {Γ : List L2.Form}

private def copies (p : PR m) : Nat → PR m
  | 0 => .zero
  | k+1 => add (copies p k) p

/-- Numerical counterpart of the *object term* l.address i. -/
def address (l : Layer) (i : Nat) (p : PR m) : PR m :=
  add (copies p (l.ps.length + 2)) (constant i)

private theorem graphAdd {x y : PR m} {ts : Fin m → Term} {a b : Term}
    (dx : D Θ Γ (graph x ts a)) (dy : D Θ Γ (graph y ts b)) :
    D Θ Γ (graph (add x y) ts (.add a b)) := by
  unfold add two
  refine graphCompIntro (T:=Θ) (Γ:=Γ) plus (Fin.cases y (fun _ => x)) ts
    (Fin.cases b (Fin.cases a Fin.elim0)) (.add a b) ?_ ?_
  case refine_2 => exact weaken (graphPlus (T:=Θ) a b) (by simp)
  intro i
  refine Fin.cases dy (fun j => ?_) i
  exact Fin.cases dx (fun k => Fin.elim0 k) j

private theorem graphCopies {p : PR m} {ts : Fin m → Term} {a : Term}
    (h : D Θ Γ (graph p ts a)) (k : Nat) :
    D Θ Γ (graph (copies p k) ts (.mul a (.num k))) := by
  induction k with
  | zero => exact eqSymm (lift (.ax (.pa5 a)))
  | succ k ih =>
    rw [copies]
    exact graphEqOutput _ _ (eqSymm (lift (.ax (.pa6 a (.num k))))) (graphAdd ih h)

private theorem graphConst (ts : Fin m → Term) (i : Nat) :
    D Θ Γ (graph (constant i) ts (.num i)) := by
  induction i with
  | zero => exact eqRefl _
  | succ i ih =>
    rw [constant]
    exact graphCompIntro .succ (fun _ => constant i) ts (fun _ => .num i)
      (.succ (.num i)) (fun _ => ih) (eqRefl _)

theorem address_graph (l : Layer) (i : Nat) {p : PR m} {ts : Fin m → Term} {a : Term}
    (h : D Θ Γ (graph p ts a)) :
    D Θ Γ (graph (address l i p) ts (l.address i a)) := by
  unfold address Layer.address Pi11CA0.Tests.tag
  exact graphAdd (graphCopies h _) (graphConst ts _)

/-- Carry the single old parameter through the first row. -/
def carry (l : Layer) : {m : Nat} → Relation m → Relation m
  | _, .check p => .check p
  | _, .mem _ p => .mem l.J (address l 0 p)
  | _, .imp p q => .imp (carry l p) (carry l q)
  | _, .neg p => .neg (carry l p)
  | _, .all p => .all (carry l p)

theorem carry_names (l : Layer) (p : Relation m) (X : Nat) (e : X ≠ l.J) :
    X ∉ (carry l p).setNames := by
  induction p <;> simp_all [carry,setNames]

theorem carry_bit (l : Layer) (setup : D Pi11CA0.Extra Γ l.setup)
    (p : PR m) (ts : Fin m → Term) (a : Term)
    (h : D Pi11CA0.Extra Γ (graph p ts a)) :
    D Pi11CA0.Extra Γ ((carry l (.mem l.I p)).compile ts) ↔
      D Pi11CA0.Extra Γ ((Relation.mem l.I p).compile ts) := by
  rw [carry, memCompileValue _ _ _ _ (address_graph l 0 h), memCompileValue _ _ _ _ h]
  have e := l.project setup a
  exact ⟨mp ((under _ Γ).iff_mp e), mp ((under _ Γ).iff_mpr e)⟩

/-- Internal reindexing of a predicate with precisely one allowed set
parameter. The input terms need satisfy no bound. -/
theorem carry_read (l : Layer) (setup : D Pi11CA0.Extra Γ l.setup)
    (p : Relation m) (ts : Fin m → Term) (scope : ∀ X ∈ p.setNames, X = l.I) :
    D Pi11CA0.Extra Γ ((carry l p).compile ts) ↔
      D Pi11CA0.Extra Γ (p.compile ts) := by
  induction p generalizing Γ with
  | check _ => rfl
  | mem X p =>
    have e := scope X (by simp [setNames])
    subst X
    constructor
    · intro h
      apply withGraphValue p ts _ []
      intro y _ eq
      exact (carry_bit l (weaken setup (fun _ e => List.mem_append_left _ e)) p ts _ eq).mp
        (weaken h (fun _ e => List.mem_append_left _ e))
    · intro h
      apply withGraphValue p ts _ []
      intro y _ eq
      exact (carry_bit l (weaken setup (fun _ e => List.mem_append_left _ e)) p ts _ eq).mpr
        (weaken h (fun _ e => List.mem_append_left _ e))
  | imp p q ih jh =>
    have a := fun X (h : X ∈ p.setNames) => scope X (List.mem_append_left _ h)
    have b := fun X (h : X ∈ q.setNames) => scope X (List.mem_append_right _ h)
    constructor
    · intro h
      apply introImp
      have ext : ∀ f ∈ Γ, f ∈ Γ++[p.compile ts] := fun _ e => List.mem_append_left _ e
      exact (jh (weaken setup ext) ts b).mp (mp (weaken h ext)
        ((ih (weaken setup ext) ts a).mpr (hyp (by simp))))
    · intro h
      apply introImp
      have ext : ∀ f ∈ Γ, f ∈ Γ++[(carry l p).compile ts] := fun _ e => List.mem_append_left _ e
      exact (jh (weaken setup ext) ts b).mpr (mp (weaken h ext)
        ((ih (weaken setup ext) ts a).mp (hyp (by simp))))
  | neg p ih =>
    constructor
    · intro h
      have ext : ∀ f ∈ Γ, f ∈ Γ++[p.compile ts] := fun _ e => List.mem_append_left _ e
      exact mp ((under _ Γ).contrapos
        (introImp ((ih (weaken setup ext) ts scope).mpr (hyp (by simp))))) h
    · intro h
      have ext : ∀ f ∈ Γ, f ∈ Γ++[(carry l p).compile ts] := fun _ e => List.mem_append_left _ e
      exact mp ((under _ Γ).contrapos
        (introImp ((ih (weaken setup ext) ts scope).mp (hyp (by simp))))) h
  | all p ih =>
    constructor
    · intro h
      apply allCompileIntroFresh p ts []
      intro y _ _ _
      exact (ih setup (Fin.cases (.var y) ts) scope).mp
        (allCompileElim (carry l p) ts (.var y) h)
    · intro h
      apply allCompileIntroFresh (carry l p) ts []
      intro y _ _ _
      exact (ih setup (Fin.cases (.var y) ts) scope).mpr
        (allCompileElim p ts (.var y) h)

/-! ## Arithmetic interpretation at one level -/

def bodies (d k : Nat) : List Form :=
  (forms 1 (max d 2)).filter (Form.check k (max d 2) 1)

theorem admitted {a : Form} {k : Nat} :
    a ∈ bodies d k ↔ a.fits 1 ∧ a.level ≤ k ∧ a.heightCode ≤ max d 2 := by
  simp only [bodies,List.mem_filter,Form.checked]
  exact ⟨And.right, fun h => ⟨mem_forms h.1 h.2.2, h⟩⟩

structure Stage where
  I : Nat
  T : Relation 2
  prev : List Form
  onlyInput : ∀ X ∈ T.setNames, X = I

def start (n d H : Nat) : Stage where
  I := H
  T := ConeForm.T (boardNextPR n d) H
  prev := []
  onlyInput := by simp [ConeForm.T_setNames]

/-- An ordinary binder reads the index of its body in the immediately
preceding bank. The domain theorem below ensures the index exists. -/
def lookup (ps : List Form) (b : Form) : PR 2 :=
  add (copies (pair (.proj 0) (.proj 1)) (ps.length + 2)) (constant (ps.idxOf b + 1))

def certified (n d : Nat) (b : Form) : Relation 2 :=
  .ex (.check (two (Fold.certificatePR n d)
    (pair (.proj 2) (pair (constant (formEncode b)) (.proj 1))) (.proj 0)))

theorem certified_holds {U : Type} (M : U → Nat → Prop) (σ : L2.IndexEnv U)
    (n d : Nat) (p : Fold.Row) :
    (certified n d p.body).holds M σ
        (twoArgs (Graded.Code.box (payload.box p.value)) p.age) ↔ Fold.Certificate n d p := by
  rw [certified,holds_ex,← Fold.certificatePR_exact]
  simp only [holds,runTwo,runPair,runConstant]
  rfl

/-- Free slots can have distinct arithmetical payload parameters.
Neither stored form constructor captures this environment. -/
def value (n d : Nat) (s : Stage) (U : Nat → Nat) : Form → Relation 2
  | .out => sees (ends s.T) (.proj 1) (.proj 0)
  | .slot i => sees (slot (U i)) (constant i) (.proj 0)
  | .arr a b => arrow s.T (value n d s U a) (value n d s U b)
  | .closed b => .mem s.I (lookup s.prev b)
  | .fold b => certified n d b

theorem support (n d : Nat) (s : Stage) (U : Nat → Nat) {a : Form} {z : Nat}
    (fit : a.fits z) (X : Nat) (ne : X ≠ s.I) (fresh : ∀ i < z, X ≠ U i) :
    X ∉ (value n d s U a).setNames := by
  have e : X ∉ s.T.setNames := fun h => ne (s.onlyInput X h)
  induction a with
  | out =>
    simp [value,sees,ends,Relation.ex,Relation.and,same,atTwo,setNames,mapSets,e]
  | slot i =>
    simp only [Form.fits,decide_eq_true_eq] at fit
    simp [value,sees,slot,same,setNames,mapSets,fresh i fit]
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    simp [value,arrow,G,ready,atTwo,setNames,mapSets,e,ih fit.1,jh fit.2]
  | closed _ => simp [value,setNames,ne]
  | fold _ => simp [value,certified,Relation.ex,setNames]

theorem agrees_simple {s : Stage} {X : Nat} {a : Form} {S : Relation 2}
    (h : simple s.T X a = some S) : value n d s (fun _ => X) a = S := by
  induction a generalizing S with
  | out => simpa [value,simple] using h
  | slot i =>
    cases i <;> simp [simple] at h
    subst S
    rfl
  | arr a b ih jh =>
    cases ha : simple s.T X a <;> cases hb : simple s.T X b <;> simp [simple,ha,hb] at h
    subst S
    simp only [value,ih ha,jh hb]
  | _ => simp [simple] at h

def test (n d : Nat) (s : Stage) (a : Form) : L2.Form :=
  (opening s.T (value n d s (fun _ => s.I + 1) a)).compile (fun _ => .var 1)

def bank (n d i : Nat) (s : Stage) : Layer where
  I := s.I
  J := s.I + 2
  U := s.I + 1
  x := 1
  z := 2
  ps := (bodies d i).map (test n d s)
  ji := by omega
  ju := by omega
  ui := by omega
  xz := by decide
  arith p hp := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact compile_arith _ _
  scopedSets p hp X hX := by
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hp
    rw [test,compileSetNames] at hX
    by_cases hx : X = s.I
    · exact .inl hx
    by_cases hy : X = s.I+1
    · exact .inr hy
    have fr : X ∉ s.T.setNames := fun e => hx (s.onlyInput X e)
    exact False.elim (opening_support _ _ _ fr
      (support n d s (fun _ => s.I+1) (admitted.mp h).1 X hx (fun _ _ => hy)) hX)
  fresh p hp := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    intro h
    obtain ⟨j,hj⟩ := compile_numScope _ _ _ h
    simp [Term.vars] at hj

def advance (n d i : Nat) (s : Stage) : Stage where
  I := (bank n d i s).J
  T := carry (bank n d i s) s.T
  prev := bodies d i
  onlyInput X h := Classical.byContradiction fun e => carry_names _ _ X e h

theorem advance_read (n d i : Nat) (s : Stage) (ts : Fin 2 → Term)
    (h : D Pi11CA0.Extra Γ (bank n d i s).setup) :
    D Pi11CA0.Extra Γ ((advance n d i s).T.compile ts) ↔ D Pi11CA0.Extra Γ (s.T.compile ts) :=
  carry_read _ h _ ts s.onlyInput

theorem row_index (n : Nat) (s : Stage) {a : Form} {i : Nat} (h : a ∈ bodies d i) :
    (bank n d i s).ps[(bodies d i).idxOf a]? = some (test n d s a) := by
  have lt := List.idxOf_lt_length_iff.mpr h
  change ((bodies d i).map (test n d s))[_]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem row (n : Nat) (s : Stage) {a : Form} {i : Nat} (h : a ∈ bodies d i)
    (setup : D Pi11CA0.Extra Γ (bank n d i s).setup) :
    D Pi11CA0.Extra Γ (.iff
      (.mem ((bank n d i s).address ((bodies d i).idxOf a + 1) (.var 0)) (s.I+2))
      (.all1 (s.I+1) ((test n d s a).subst0 1 (.var 0)))) :=
  (bank n d i s).row setup (row_index n s h) (y:=0)
    (show (1:Nat) ≠ 0 by decide) (compileSafeSmall _ 1 0 (by decide) _)

theorem lookup_address (n d i : Nat) (s : Stage) (a : Form) :
    lookup (bodies d i) a =
      address (bank n d i s) ((bodies d i).idxOf a + 1) (pair (.proj 0) (.proj 1)) := by
  simp only [address,bank,List.length_map,lookup]

/-- Reading a binder whose argument pair has the specified graph value.
The body of the universal has no parameter from U. -/
theorem closed_read (n : Nat) (s : Stage) (U : Nat → Nat) {a : Form} {i z : Nat}
    (ok : (Form.closed a).check (i+1) (max d 2) z)
    (ts : Fin 2 → Term)
    (eq : D Pi11CA0.Extra Γ (graph (pair (.proj 0) (.proj 1)) ts (.var 0)))
    (setup : D Pi11CA0.Extra Γ (bank n d i s).setup) :
    D Pi11CA0.Extra Γ ((value n d (advance n d i s) U (.closed a)).compile ts) ↔
    D Pi11CA0.Extra Γ (.all1 (s.I+1) ((test n d s a).subst0 1 (.var 0))) := by
  obtain ⟨fit,lev,height⟩ := Form.checked.mp ok
  rw [Form.level] at lev
  rw [Form.heightCode] at height
  have h : a ∈ bodies d i := admitted.mpr ⟨fit,by omega,by omega⟩
  have e := row n s h setup
  change D Pi11CA0.Extra Γ ((Relation.mem (s.I+2) (lookup (bodies d i) a)).compile ts) ↔ _
  rw [lookup_address n d i s,memCompileValue _ _ _ _ (address_graph _ _ eq)]
  exact ⟨mp ((under _ Γ).iff_mp e),mp ((under _ Γ).iff_mpr e)⟩

/-! ## External iteration -/

def level (n d H : Nat) : Nat → Stage
  | 0 => start n d H
  | i+1 => advance n d i (level n d H i)

def tower (n d H : Nat) : Nat → List Layer
  | 0 => []
  | i+1 => tower n d H i ++ [bank n d i (level n d H i)]

def resolved (d : Nat) (s : Stage) : Form → Prop
  | .out => True
  | .slot _ => True
  | .arr a b => resolved d s a ∧ resolved d s b
  | .closed a => a ∈ s.prev
  | .fold a => Fold.bodyOK d a

/-- Every closed operand actually has a previous row. At level zero
there is no ordinary binder, and all folds have plain bodies. -/
theorem resolved_all (n H : Nat) {a : Form} {i z : Nat}
    (h : a.check i (max d 2) z) : resolved d (level n d H i) a := by
  induction a with
  | out | slot _ => trivial
  | arr a b ih jh =>
    obtain ⟨fit,l,ht⟩ := Form.checked.mp h
    simp only [Form.fits,Bool.and_eq_true] at fit
    simp only [Form.level,Form.heightCode] at l ht
    exact ⟨ih (Form.checked.mpr ⟨fit.1, by omega, by omega⟩),
      jh (Form.checked.mpr ⟨fit.2, by omega, by omega⟩)⟩
  | closed a =>
    obtain ⟨fit,l,ht⟩ := Form.checked.mp h
    simp only [Form.level,Form.heightCode] at l ht
    cases i with
    | zero => omega
    | succ i =>
      change a ∈ bodies d i
      exact admitted.mpr ⟨fit,by omega,by omega⟩
  | fold a =>
    obtain ⟨fit,_,ht⟩ := Form.checked.mp h
    simp only [Form.fits,Bool.and_eq_true] at fit
    rw [Form.heightCode] at ht
    exact ⟨fit.2,fit.1,by omega⟩

open L2Logic.Pi11CA0.Tests (Nested output definition clauses clause)

/-- No previous payload can occur as a free parameter of the row. -/
theorem setup_scope (l : Layer) {X : Nat} (hi : X ≠ l.I) (hj : X ≠ l.J) (hu : X ≠ l.U) :
    X ∉ l.setup.freeSetVars := by
  have aux (ps : List L2.Form) (k : Nat) (h : ∀ p ∈ ps, X ∉ p.freeSetVars) :
      X ∉ (clauses (l.ps.length+1) l.x (.var l.z) k ps).freeSetVars := by
    induction ps generalizing k with
    | nil => simp [clauses,L2.Form.freeSetVars]
    | cons p ps ih =>
      have tail := ih (k+1) (fun q hq => h q (by simp [hq]))
      simp [clauses,clause,L2.Form.and,L2.Form.freeSetVars,h p (by simp),tail]
  have h := aux (.mem (.var l.x) l.I :: l.ps) 0 (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · simp [L2.Form.freeSetVars,hi]
    intro e
    exact (l.scopedSets p h X e).elim hi hu)
  simp [Layer.setup,definition,L2.Form.iff,L2.Form.and,L2.Form.freeSetVars,hj,h]

private theorem snoc {I : Nat} {ls : List Layer} {l : Layer}
    (h : Nested Γ I ls) (e : l.I = output I ls)
    (fr : ∀ p ∈ Γ ++ ls.map Layer.setup, l.J ∉ p.freeSetVars) : Nested Γ I (ls ++ [l]) := by
  induction ls generalizing Γ I with
  | nil => exact ⟨e,by simpa using fr,trivial⟩
  | cons a as ih =>
    exact ⟨h.1,h.2.1,ih h.2.2 e (by simpa [List.append_assoc] using fr)⟩

theorem top (n d H k : Nat) : output H (tower n d H k) = (level n d H k).I := by
  have aux (ls : List Layer) (l : Layer) (I : Nat) : output I (ls ++ [l]) = l.J := by
    induction ls generalizing I with
    | nil => rfl
    | cons a as ih => exact ih a.J
  cases k with
  | zero => rfl
  | succ k =>
    rw [tower,aux]
    rfl

theorem name_lower (n d H k : Nat) : H ≤ (level n d H k).I := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ 2)

theorem bounded (n d H k : Nat) :
    ∀ l ∈ tower n d H k, H ≤ l.I ∧ l.I < l.U ∧ l.U < l.J ∧ l.J ≤ (level n d H k).I := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have base := name_lower n d H k
    intro l h
    rw [tower,List.mem_append,List.mem_singleton] at h
    change _ ∧ _ ∧ _ ∧ l.J ≤ (level n d H k).I + 2
    rcases h with h | rfl
    · have := ih l h
      omega
    · exact ⟨base,Nat.lt_succ_self _,Nat.lt_succ_self _,Nat.le_refl _⟩

theorem nested (n d H k : Nat) (fr : ∀ p ∈ Γ, ∀ X ∈ p.freeSetVars, X ≤ H) :
    Nested Γ H (tower n d H k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [tower]
    apply snoc ih (top n d H k).symm
    have base := name_lower n d H k
    intro p hp
    change (level n d H k).I + 2 ∉ p.freeSetVars
    rcases List.mem_append.mp hp with h | h
    · intro e
      have := fr p h _ e
      omega
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      have := bounded n d H k l hl
      apply setup_scope <;> omega

/-- Literal membership of H from a single term and the last table. -/
theorem read_H (n d H k : Nat) (fr : ∀ p ∈ Γ, ∀ X ∈ p.freeSetVars, X ≤ H) (a : Term) :
    D Pi11CA0.Extra (Γ ++ (tower n d H k).map Layer.setup)
      (.iff (.mem (Pi11CA0.Tests.carry a (tower n d H k)) (level n d H k).I) (.mem a H)) := by
  rw [← top]
  exact Pi11CA0.Tests.readThrough (nested n d H k fr) a

/-- Internal transport of the *whole* T formula, including all of its
numerical quantifiers, back to the board at parameters n,d. -/
theorem read_T (n d H k : Nat) (ts : Fin 2 → Term)
    (ht : ∀ l ∈ tower n d H k, D Pi11CA0.Extra Γ l.setup) :
    D Pi11CA0.Extra Γ ((level n d H k).T.compile ts) ↔
      D Pi11CA0.Extra Γ ((ConeForm.T (boardNextPR n d) H).compile ts) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [level,advance_read n d k _ _ (ht _ (by simp [tower]))]
    exact ih (fun l h => ht l (by simp [tower,h]))

theorem discharge (n d H k : Nat) {goal : L2.Form}
    (fr : ∀ p ∈ Γ, ∀ X ∈ p.freeSetVars, X ≤ H)
    (fg : ∀ X ∈ goal.freeSetVars, X ≤ H)
    (proof : D Pi11CA0.Extra (Γ ++ (tower n d H k).map Layer.setup) goal) :
    D Pi11CA0.Extra Γ goal := by
  refine Pi11CA0.Tests.discharge (nested n d H k fr) ?_ proof
  intro l hl h
  have h₁ := fg _ h
  have h₂ := bounded n d H k l hl
  omega

/-- Simple opening formulas are exactly the matrices previously used
for the smaller, simple-only first table. Indices depend on the roster. -/
theorem simple_matrix (n d H : Nat) (a : Form) (S : Relation 2)
    (h : simple (ConeForm.T (boardNextPR n d) H) (H+1) a = some S) :
    test n d (start n d H) a = matrix (boardNextPR n d) H S := by
  rw [test,agrees_simple (X:= (start n d H).I+1) (s:=start n d H) (a:=a) (S:=S) h]
  rfl

end Aperture.Graded.Port.Numerical.Layers
