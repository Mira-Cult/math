import L2Logic.Pi11CA0
import L2Logic.ArithmeticOrderLemmas
import L2Logic.AlphaRename
import L2Logic.WeakSubstitution

/-!
# A finite table of universal one-set tests in the object calculus

Search terms · Π¹₁ comprehension | arithmetic projections | finite test bank |
tagged rows | template table | set parameters | closed universal

For a fixed list of arithmetic matrices with a common set variable U
and tuple variable x, one comprehension instance suffices. Row i at y
is read at the object term y * (length + 1) + i. The unused last
remainder is immaterial. The number y may itself code a tuple.
The proof of disjointness and recovery uses object division uniqueness,
so the access law applies to nonstandard y as well.
-/

set_option autoImplicit false
namespace L2Logic.Pi11CA0.Tests
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context
open LogicCommon.Hilbert

abbrev T := Pi11CA0.Extra
variable {Θ : Form → Prop}

def tag (n i : Nat) (a : Term) : Term := .add (.mul a (.num (n+1))) (.num i)

/-- Each clause ranges over every possible tuple in the model. -/
def clause (n x : Nat) (a : Term) (i : Nat) (p : Form) :=
  Form.all0 x (.imp (.eq a (tag n i (.var x))) p)

def clauses (n x : Nat) (a : Term) : Nat → List Form → Form
  | _, [] => .eq .zero .zero
  | i, p :: ps => .and (clause n x a i p) (clauses n x a (i+1) ps)

def definition (z x U J : Nat) (ps : List Form) :=
  Form.all0 z (.iff (.mem (.var z) J) (.all1 U (clauses ps.length x (.var z) 0 ps)))

variable {n i j k x y z U J : Nat} {ps : List Form} {p : Form} {Γ : List Form}

private theorem matrix (n x : Nat) (a : Term) (k : Nat)
    (arith : ∀ p ∈ ps, IsArith p) (fresh : ∀ p ∈ ps, J ∉ p.freeSetVars) :
    IsArith (clauses n x a k ps) ∧ J ∉ (clauses n x a k ps).freeSetVars := by
  induction ps generalizing k with
  | nil => simp [clauses,IsArith,Form.freeSetVars]
  | cons p ps ih =>
    have tail := ih (k+1) (fun q h => arith q (by simp [h])) (fun q h => fresh q (by simp [h]))
    simp [clauses,clause,Form.and,Form.freeSetVars,IsArith,arith p (by simp),
      fresh p (by simp),tail]

theorem comprehension (z x U J : Nat) (ps : List Form)
    (arith : ∀ p ∈ ps, IsArith p) (fresh : ∀ p ∈ ps, J ∉ p.freeSetVars) :
    Pi11CA0.Derives (.ex1 J (definition z x U J ps)) := by
  let data : Pi11CA0.Data := ⟨z,J,.all1 U (clauses ps.length x (.var z) 0 ps)⟩
  obtain ⟨ha,hf⟩ := matrix ps.length x (.var z) 0 arith fresh
  have ok : data.Valid := by
    refine ⟨arithPi11 (clauses ps.length x (.var z) 0 ps) ha, ?_⟩
    simp [data,Form.freeSetVars,hf]
  exact .extra ⟨data,ok,rfl⟩

private theorem tagBound (h : i ≤ n) : D Θ Γ (.lt (.num i) (.num (n+1))) := by
  induction h with
  | refl => exact ltSuccFromEq (eqRefl _)
  | step _ ih => exact ltSuccRight ih

private theorem distinct {goal : Form} (ne : i ≠ j)
    (e : D Θ Γ (.eq (.num i) (.num j))) : D Θ Γ goal := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact False.elim (ne rfl)
    | succ j => exact mp (mp ((under Θ Γ).ex_falso _ _) (lift (.ax (.pa1 (.num j))))) (eqSymm e)
  | succ i ih =>
    cases j with
    | zero => exact mp (mp ((under Θ Γ).ex_falso _ _) (lift (.ax (.pa1 (.num i))))) e
    | succ j => exact ih (fun h => ne (congrArg Nat.succ h)) (succInject e)

/-- Under equality of addresses the object theory recovers both fields. -/
theorem recover {a b : Term} (hi : i ≤ n) (hj : j ≤ n)
    (e : D Θ Γ (.eq (tag n i a) (tag n j b))) :
    D Θ Γ (.and (.eq a b) (.eq (.num i) (.num j))) :=
  divisionUnique (a:=tag n i a) (s:=.num n)
    ((under Θ Γ).and_intro (eqRefl _) (tagBound hi))
    ((under Θ Γ).and_intro e (tagBound hj))

private theorem numVars (n : Nat) : (Term.num n).vars = [] := by
  induction n <;> simp_all [Term.num,Term.vars]

private theorem tagSubst (n i y : Nat) (a : Term) :
    (tag n i (.var y)).subst y a = tag n i a := by
  simp [tag,Term.subst,PALogic.PAControls.term_subst_of_not_mem (.num _) y a (by simp [numVars])]

private theorem instantiate (n i k : Nat) (xz : x ≠ z) (xy : x ≠ y)
    (fresh : ∀ p ∈ ps, z ∉ p.freeNumVars) :
    WeakSafe z (tag n i (.var y)) (clauses n x (.var z) k ps) ∧
    (clauses n x (.var z) k ps).subst0 z (tag n i (.var y)) =
      clauses n x (tag n i (.var y)) k ps := by
  induction ps generalizing k with
  | nil => exact ⟨trivial,rfl⟩
  | cons p ps ih =>
    obtain ⟨sf,eq⟩ := ih (k+1) (fun q h => fresh q (by simp [h]))
    have f := fresh p (by simp)
    have fixed := PALogic.PAControls.term_subst_of_not_mem (tag n k (.var x)) z
      (tag n i (.var y)) (by simp [tag,Term.vars,numVars,Ne.symm xz])
    constructor
    · simp only [clauses,Form.and,WeakSafe]
      exact ⟨.inr (.inr ⟨by simp [tag,Term.vars,numVars,xy],trivial,weakOfFresh _ _ _ f⟩),sf⟩
    · simp only [clauses,Form.and,clause,Form.subst0,Term.subst,xz,ite_false,ite_true,
        fixed,substNumFresh p z _ f,eq]

private theorem selectClause {a : Term} (h : ps[i]? = some p)
    (proof : D Θ Γ (clauses n x a k ps)) : D Θ Γ (clause n x a (k+i) p) := by
  induction ps generalizing i k with
  | nil => simp at h
  | cons q ps ih =>
    rw [clauses] at proof
    cases i with
    | zero =>
      simp at h
      subst q
      exact mp ((under Θ Γ).and_left _ _) proof
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [show k + (i+1) = k+1+i by omega]
      exact ih h (mp ((under Θ Γ).and_right _ _) proof)

private theorem collectClauses {a : Term}
    (branch : ∀ j q, ps[j]? = some q → D Θ Γ (clause n x a (k+j) q)) :
    D Θ Γ (clauses n x a k ps) := by
  induction ps generalizing k with
  | nil => exact eqRefl .zero
  | cons p ps ih =>
    rw [clauses]
    apply (under Θ Γ).and_intro (branch 0 p rfl)
    apply ih
    intro j q e
    rw [show k+1+j = k+(j+1) by omega]
    exact branch (j+1) q e

private theorem single (h : ps[i]? = some p) (xy : x ≠ y)
    (safe : SafeSubst0 x (.var y) p) (U : Nat) :
    D Θ [] (.iff (.all1 U (clauses ps.length x (tag ps.length i (.var y)) 0 ps))
       (.all1 U (p.subst0 x (.var y)))) := by
  let a := tag ps.length i (.var y)
  let whole := Form.all1 U (clauses ps.length x a 0 ps)
  let part := Form.all1 U (p.subst0 x (.var y))
  apply iffIntro
  · apply introImp
    apply gen1 _ (by simp [Form.freeSetVars])
    have sel := selectClause h (all1Self (hyp (T:=Θ) (Γ:=[whole]) (p:=whole) (by simp)))
    rw [Nat.zero_add,clause] at sel
    have sub := all0Elim sel (.var y) ⟨trivial,safe⟩
    have fixed := PALogic.PAControls.term_subst_of_not_mem a x (.var y)
      (by simp [a,tag,Term.vars,numVars,xy])
    rw [Form.subst0,Form.subst0,fixed,tagSubst] at sub
    exact mp sub (eqRefl _)
  · apply introImp
    apply gen1 _ (by simp [Form.freeSetVars])
    apply collectClauses
    intro j q e
    rw [Nat.zero_add,clause]
    apply gen0 _ (by simpa [Form.freeNumVars] using formVarRemoved p x y xy)
    apply introImp
    let Δ := [part, Form.eq a (tag ps.length j (.var x))]
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp e
    have both := recover (Θ:=Θ) (Γ:=Δ) (a:=.var y) (b:=.var x)
      (Nat.le_of_lt hi) (Nat.le_of_lt hj) (hyp (by simp [Δ,a]))
    by_cases same : i = j
    · subst j
      have eq : q = p := Option.some.inj (e.symm.trans h)
      rw [eq]
      have swap : D Θ Δ (.eq (.var y) (.var x)) := mp ((under Θ Δ).and_left _ _) both
      have val : D Θ Δ (p.subst0 x (.var y)) := all1Self (X:=U) (hyp (by simp [Δ,part]))
      have rule := lift (T:=Θ) (Γ:=Δ) (.ax (.eqSubst x (.var y) (.var x) p safe (safeNumSelf _ _)))
      rw [substNumSelf] at rule
      exact mp (mp rule swap) val
    · exact distinct same (mp ((under Θ Δ).and_right _ _) both)

/-- Exact access inside a proof. Only the syntactic guards for substitution
are needed once the literal table equation is available. -/
theorem access (ht : D Θ Γ (definition z x U J ps)) (h : ps[i]? = some p)
    (xz : x ≠ z) (xy : x ≠ y) (fresh : ∀ q ∈ ps, z ∉ q.freeNumVars)
    (safe : SafeSubst0 x (.var y) p) :
    D Θ Γ (.iff (.mem (tag ps.length i (.var y)) J) (.all1 U (p.subst0 x (.var y)))) := by
  obtain ⟨sf,eq⟩ := instantiate ps.length i 0 xz xy fresh
  have hs := all0ElimWeak ht (tag ps.length i (.var y)) (by
    simp [Form.iff,Form.and,WeakSafe,sf])
  simp only [Form.iff,Form.and,Form.subst0,Term.subst,ite_true,eq] at hs
  exact iffTrans hs (lift (single h xy safe U))

/-- Prepending the membership test for the previous table makes every
one of its bits arithmetically readable from the new table. -/
theorem previous {I : Nat}
    (ht : D Θ Γ (definition z x U J (.mem (.var x) I :: ps))) (ui : U ≠ I)
    (xz : x ≠ z) (xy : x ≠ y) (fresh : ∀ q ∈ ps, z ∉ q.freeNumVars) :
    D Θ Γ (.iff (.mem (tag (ps.length+1) 0 (.var y)) J) (.mem (.var y) I)) := by
  have row := access (y:=y) ht (i:=0) (p:=.mem (.var x) I) rfl xz xy (by
    intro q h
    rcases List.mem_cons.mp h with rfl|h
    · simp [Form.freeNumVars,Term.vars,Ne.symm xz]
    · exact fresh q h) trivial
  simp only [Form.subst0,Term.subst,ite_true] at row
  apply iffTrans row
  exact iffIntro (introImp (all1Self (X:=U) (hyp (by simp))))
    (lift (.ax (.all1Vacuous U _ (by simp [Form.freeSetVars,ui]))))


/-- One closed layer over I. Only I and the locally bound payload U may
occur free in any test. The leading row copies the previous table. -/
structure Layer where
  I : Nat
  J : Nat
  U : Nat
  x : Nat
  z : Nat
  ps : List Form
  ji : J ≠ I
  ju : J ≠ U
  ui : U ≠ I
  xz : x ≠ z
  arith : ∀ p ∈ ps, IsArith p
  scopedSets : ∀ p ∈ ps, ∀ X ∈ p.freeSetVars, X = I ∨ X = U
  fresh : ∀ p ∈ ps, z ∉ p.freeNumVars

namespace Layer
variable (l : Layer)

def setup := definition l.z l.x l.U l.J (.mem (.var l.x) l.I :: l.ps)

theorem derives : Pi11CA0.Derives (.ex1 l.J l.setup) := by
  apply comprehension
  · intro p h
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    exact l.arith p h
  · intro p h
    rcases List.mem_cons.mp h with rfl | h
    · simp [Form.freeSetVars,l.ji]
    intro e
    exact (l.scopedSets p h l.J e).elim l.ji l.ju

def address (i : Nat) (a : Term) := tag (l.ps.length+1) i a

theorem row (ht : D Θ Γ l.setup) (h : l.ps[i]? = some p)
    (xy : l.x ≠ y) (safe : SafeSubst0 l.x (.var y) p) :
    D Θ Γ (.iff (.mem (l.address (i+1) (.var y)) l.J)
      (.all1 l.U (p.subst0 l.x (.var y)))) := by
  apply access ht (i:=i+1) h l.xz xy _ safe
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · simp [Form.freeNumVars,Term.vars,Ne.symm l.xz]
  · exact l.fresh q hq

private theorem setupFresh (yf : ∀ p ∈ l.ps, y ∉ p.freeNumVars)
    (yx : y ≠ l.x) (yz : y ≠ l.z) : y ∉ l.setup.freeNumVars := by
  have aux (k : Nat) (ps : List Form) (h : ∀ q ∈ ps, y ∉ q.freeNumVars) :
      y ∉ (clauses (l.ps.length+1) l.x (.var l.z) k ps).freeNumVars := by
    induction ps generalizing k with
    | nil => simp [clauses,Form.freeNumVars,Term.vars]
    | cons q qs ih =>
      have ht := ih (k+1) (fun r hr => h r (by simp [hr]))
      simp [clauses,clause,Form.and,Form.freeNumVars,tag,Term.vars,numVars,
        h q (by simp),ht,yx,yz]
  have hg := aux 0 (.mem (.var l.x) l.I :: l.ps) (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simp [Form.freeNumVars,Term.vars,yx]
    · exact yf p hp)
  simp [setup,definition,Form.iff,Form.and,Form.freeNumVars,Term.vars,yz,hg]

/-- The inherited predicate can be applied at any term, in particular
at the code of a row in a still earlier table. -/
theorem project (ht : D Θ Γ l.setup) (a : Term) :
    D Θ Γ (.iff (.mem (l.address 0 a) l.J) (.mem a l.I)) := by
  let avoid := l.x :: l.z :: l.ps.flatMap Form.freeNumVars
  let b := PALogic.PAControls.freshVar avoid
  have fr : b ∉ avoid := PALogic.PAControls.freshVar_not_mem _
  simp only [avoid,List.mem_cons,List.mem_flatMap,not_or] at fr
  have f := l.setupFresh (y:=b)
    (fun q h e => fr.2.2 ⟨q,h,e⟩) fr.1 fr.2.1
  have all : D Θ [l.setup] (.all0 b
      (.iff (.mem (l.address 0 (.var b)) l.J) (.mem (.var b) l.I))) :=
    gen0 (previous (hyp (p:=l.setup) (by simp)) l.ui l.xz (Ne.symm fr.1) l.fresh)
      (by simpa using f)
  have prop := all0Elim all a (by simp [Form.iff,Form.and,SafeSubst0])
  simp only [Form.iff,Form.and,Form.subst0,address,tagSubst,Term.subst,ite_true] at prop
  exact mp (lift (introImp (Γ:=[]) (p:=l.setup) prop)) ht
end Layer

/-- External finite iteration. The predecessor table must be the one
selected at the previous level. Each new table name is an eigenvariable. -/
def Nested (Γ : List Form) (I : Nat) : List Layer → Prop
  | [] => True
  | l::ls => l.I = I ∧ (∀ p ∈ Γ, l.J ∉ p.freeSetVars) ∧ Nested (Γ++[l.setup]) l.J ls

/-- Remove every table assumption from a proof with a fresh conclusion. -/
theorem discharge {I : Nat} {ls : List Layer} {goal : Form} (nest : Nested Γ I ls)
    (closed : ∀ l ∈ ls, l.J ∉ goal.freeSetVars)
    (proof : D T (Γ ++ ls.map Layer.setup) goal) : D T Γ goal := by
  induction ls generalizing Γ I with
  | nil => simpa using proof
  | cons l ls ih =>
    have body := ih nest.2.2 (fun k h => closed k (by simp [h]))
      (by simpa [List.append_assoc] using proof)
    exact ex1Elim (lift l.derives) body nest.2.1 (closed l (by simp))


def carry (a : Term) : List Layer → Term
  | [] => a
  | l::ls => carry (l.address 0 a) ls

def output (I : Nat) : List Layer → Nat
  | [] => I
  | l::ls => output l.J ls

/-- Starting anywhere in a nested stack of table equations, a single
arithmetic membership at the top reads the old bit. The index term
contains no set names, even when intermediate predicates do. -/
theorem readThrough {I : Nat} {ls : List Layer} (nest : Nested Γ I ls)
    (a : Term) : D Θ (Γ ++ ls.map Layer.setup)
      (.iff (.mem (carry a ls) (output I ls)) (.mem a I)) := by
  induction ls generalizing Γ I a with
  | nil =>
    apply iffIntro <;> apply introImp <;> exact hyp (by simp [carry,output])
  | cons l ls ih =>
    rw [carry,output,List.map_cons,← List.singleton_append,← List.append_assoc]
    refine iffTrans (ih nest.2.2 (l.address 0 a)) ?_
    rw [← nest.1]
    exact l.project (hyp (by simp)) a

/-- A universal test at an earlier layer is read from the last table.
The earlier layer can have arbitrary arithmetic predicates of its
input table and locally bound payload as its other rows. -/
theorem rowThrough {I : Nat} {l : Layer} {ls : List Layer}
    (nest : Nested Γ I (l::ls)) (h : l.ps[i]? = some p)
    (xy : l.x ≠ y) (safe : SafeSubst0 l.x (.var y) p) :
    D Θ (Γ ++ (l::ls).map Layer.setup)
      (.iff (.mem (carry (l.address (i+1) (.var y)) ls) (output l.J ls))
        (.all1 l.U (p.subst0 l.x (.var y)))) := by
  rw [List.map_cons,← List.singleton_append,← List.append_assoc]
  exact iffTrans (readThrough nest.2.2 _) (l.row (hyp (by simp)) h xy safe)

end L2Logic.Pi11CA0.Tests
