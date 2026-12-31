import L2Logic.CodedGraphs
import PALogic.PRRepresentation
import ArithmeticCoding.PrimitiveOps

/-! Arithmetic definability over any fixed roster and set assignment.
Every closure below produces an actual existing L2 formula; number
quantification and arithmetic computations do not assume an ambient
comprehension principle. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Arithmetic
open PALogic.Spec.PA PALogic.PRRepresentation L2Logic.L2 Aperture.Bridge

def Defines {n : Nat} (R : Real) (B : Assignment) (P : (Fin n→Nat)→Prop) : Prop :=
  ∀ ts : Fin n→Term, ∃ p : L2.Form, IsArith p ∧ ∀ a, holds R a B p ↔ P (fun j => (ts j).eval (lookup a))

theorem ofPA_arith (p : PALogic.Spec.PA.Form) : IsArith (ofPA p) := by
  induction p <;> simp_all [ofPA,IsArith]

theorem Defines.congr {n : Nat} {R : Real} {B : Assignment} {P Q : (Fin n→Nat)→Prop}
    (d : Defines R B P) (h : ∀ xs, P xs ↔ Q xs) : Defines R B Q := by
  intro ts
  obtain ⟨p,ha,hp⟩ := d ts
  exact ⟨p,ha,fun a => (hp a).trans (h _)⟩

theorem Defines.and {n : Nat} {R : Real} {B : Assignment} {P Q : (Fin n→Nat)→Prop}
    (d : Defines R B P) (e : Defines R B Q) : Defines R B (fun xs => P xs ∧ Q xs) := by
  intro ts
  obtain ⟨p,hp,h⟩ := d ts
  obtain ⟨q,hq,j⟩ := e ts
  refine ⟨.and p q,by exact ⟨hp,hq⟩,?_⟩
  intro a
  rw [holdsAnd,h,j]

theorem Defines.neg {n : Nat} {R : Real} {B : Assignment} {P : (Fin n→Nat)→Prop}
    (d : Defines R B P) : Defines R B (fun xs => ¬P xs) := by
  intro ts
  obtain ⟨p,hp,h⟩ := d ts
  refine ⟨.neg p,hp,fun a => ?_⟩
  change ¬holds R a B p ↔ _
  rw [h]

theorem Defines.imp {n : Nat} {R : Real} {B : Assignment} {P Q : (Fin n→Nat)→Prop}
    (d : Defines R B P) (e : Defines R B Q) : Defines R B (fun xs => P xs → Q xs) := by
  intro ts
  obtain ⟨p,hp,h⟩ := d ts
  obtain ⟨q,hq,j⟩ := e ts
  refine ⟨.imp p q,⟨hp,hq⟩,fun a => ?_⟩
  change (holds R a B p → holds R a B q) ↔ _
  rw [h,j]

theorem Defines.reindex {n m : Nat} {R : Real} {B : Assignment} {P : (Fin n→Nat)→Prop}
    (d : Defines R B P) (f : Fin n→Fin m) : Defines R B (fun xs => P (fun i => xs (f i))) :=
  fun ts => d (fun i => ts (f i))

def consTerm {n : Nat} (x : Nat) (ts : Fin n→Term) : Fin (n+1)→Term := Fin.cases (.var x) ts

theorem termCons (a : Assignment) {n : Nat} (x v : Nat) (ts : Fin n→Term)
    (fresh : ∀ j, x∉(ts j).vars) :
    (fun j : Fin (n+1) => (consTerm x ts j).eval (lookup ((x,v)::a))) =
      cons v (fun j => (ts j).eval (lookup a)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [cons,consTerm,Term.eval,lookup]
  · exact evalFresh a (ts i) x v (fresh i)

theorem Defines.ex {n : Nat} {R : Real} {B : Assignment} {P : (Fin (n+1)→Nat)→Prop}
    (d : Defines R B P) : Defines R B (fun xs => ∃ v, P (cons v xs)) := by
  intro ts
  let x := bound ts .zero
  have fresh (j : Fin n) : x∉(ts j).vars := by
    intro h; have := boundArg ts .zero j x h; omega
  obtain ⟨p,hp,h⟩ := d (consTerm x ts)
  refine ⟨.ex0 x p,hp,fun a => ?_⟩
  rw [holdsEx0]
  simp only [h]
  exact exists_congr (fun v => by rw [termCons a x v ts fresh])

theorem Defines.all {n : Nat} {R : Real} {B : Assignment} {P : (Fin (n+1)→Nat)→Prop}
    (d : Defines R B P) : Defines R B (fun xs => ∀ v, P (cons v xs)) := by
  intro ts
  let x := bound ts .zero
  have fresh (j : Fin n) : x∉(ts j).vars := by
    intro h; have := boundArg ts .zero j x h; omega
  obtain ⟨p,hp,h⟩ := d (consTerm x ts)
  refine ⟨.all0 x p,hp,fun a => ?_⟩
  change (∀ v, holds R ((x,v)::a) B p) ↔ _
  simp only [h]
  exact forall_congr' (fun v => by rw [termCons a x v ts fresh])

theorem Defines.prValue {n : Nat} (R : Real) (B : Assignment) (f : PR n) (k : Nat) :
    Defines R B (fun xs => f.eval xs=k) := by
  intro ts
  obtain ⟨p,hp⟩ := allPR f ts (.num k)
  refine ⟨ofPA p,ofPA_arith p,fun a => ?_⟩
  rw [pa_absolute,hp,PALogic.PATrace.eval_num]

theorem Defines.prGraph {n : Nat} (R : Real) (B : Assignment) (f : PR n) :
    Defines R B (fun xs : Fin (n+1)→Nat => f.eval (fun j => xs j.succ)=xs 0) := by
  intro ts
  obtain ⟨p,hp⟩ := allPR f (fun j => ts j.succ) (ts 0)
  refine ⟨ofPA p,ofPA_arith p,fun a => ?_⟩
  rw [pa_absolute,hp]

theorem Defines.graphMember (R : Real) (B : Assignment) (X : Nat) :
    Defines R B (fun xs : Fin 2→Nat => member R (lookup B X) (pair (xs 0) (xs 1))) := by
  intro ts
  let z := bound ts .zero
  have fresh (j : Fin 2) : z∉(ts j).vars := by
    intro h; have := boundArg ts .zero j z h; omega
  exact ⟨L2Logic.CodedOmega.graphMember X z (ts 0) (ts 1),graphMember_arith _ _ _ _,fun a=>graphMember_exact _ _ _ _ _ _ _ (fresh 0) (fresh 1)⟩

def pushRows : {m : Nat} → Assignment → Nat → (Fin m→Nat) → Assignment
  | 0,a,_,_ => a
  | m+1,a,lo,vs => pushRows ((lo,vs 0)::a) (lo+1) (fun i : Fin m => vs i.succ)

theorem pushRowsExact {m : Nat} (a : Assignment) (lo : Nat) (vs : Fin m→Nat) :
    lookup (pushRows a lo vs)=assign (lookup a) lo vs := by
  induction m generalizing a lo with
  | zero => exact (assignZero _ _ _).symm
  | succ m ih =>
    rw [pushRows,ih]
    change assign ((PALogic.Spec.PA.Env.update (lookup a)) lo (vs 0)) (lo+1) (fun i=>vs i.succ) = _
    rw [assignSucc]
    congr
    funext i
    exact Fin.cases rfl (fun _=>rfl) i

def exRows (lo : Nat) : Nat→L2.Form→L2.Form
  | 0,p => p
  | m+1,p => .ex0 lo (exRows (lo+1) m p)

theorem exRowsArith (m lo : Nat) (p : L2.Form) (h : IsArith p) : IsArith (exRows lo m p) := by
  induction m generalizing lo with
  | zero => exact h
  | succ m ih => exact ih (lo+1)

theorem exRowsExact (R : Real) (a B : Assignment) (m lo : Nat) (p : L2.Form) :
    holds R a B (exRows lo m p) ↔ ∃ vs : Fin m→Nat, holds R (pushRows a lo vs) B p := by
  induction m generalizing a lo with
  | zero =>
    exact ⟨fun h=>⟨Fin.elim0,h⟩,fun ⟨_,h⟩=>h⟩
  | succ m ih =>
    rw [exRows,holdsEx0]
    simp only [ih]
    constructor
    · rintro ⟨v,vs,h⟩
      exact ⟨cons v vs,h⟩
    · rintro ⟨vs,h⟩
      exact ⟨vs 0,fun i=>vs i.succ,h⟩

def conjunction : List L2.Form → L2.Form
  | [] => L2.Form.top
  | p::ps => .and p (conjunction ps)

theorem conjunctionArith (ps : List L2.Form) (h : ∀ p∈ps, IsArith p) : IsArith (conjunction ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨h p (.head _),ih (fun q hq=>h q (.tail _ hq))⟩

theorem conjunctionExact (R : Real) (a B : Assignment) (ps : List L2.Form) :
    holds R a B (conjunction ps) ↔ ∀ p∈ps, holds R a B p := by
  induction ps with
  | nil => simp [conjunction,L2.Form.top,holds,Term.eval]
  | cons p ps ih => rw [conjunction,holdsAnd,ih]; simp

/-- Substitute literal primitive-recursive computations into every
argument of an arithmetic relation, without adding function symbols
to PA or L2. The produced L2 formula uses only finite number
quantifiers and the existing primitive graph formulas. -/
theorem Defines.mapPR {n m : Nat} {R : Real} {B : Assignment} {P : (Fin n→Nat)→Prop}
    (d : Defines R B P) (g : Fin n→PR m) :
    Defines R B (fun xs => P (fun i => (g i).eval xs)) := by
  intro ts
  let lo := bound ts .zero
  let zs : Fin n→Term := fun i => .var (lo+i.val)
  obtain ⟨F,hF,HF⟩ := d zs
  let q (i : Fin n) := Classical.choose (allPR (g i) ts (zs i))
  have hq (i : Fin n) := Classical.choose_spec (allPR (g i) ts (zs i))
  let Q := fun i => ofPA (q i)
  have aq : ∀ p∈List.ofFn Q, IsArith p := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ofPA_arith _
  refine ⟨exRows lo n (.and (conjunction (List.ofFn Q)) F),
    exRowsArith _ _ _ ⟨conjunctionArith _ aq,hF⟩,fun a => ?_⟩
  rw [exRowsExact]
  simp only [holdsAnd,conjunctionExact,HF,pushRowsExact]
  constructor
  · rintro ⟨vs,hqs,hp⟩
    have vals : ∀ i, (g i).eval (fun j => (ts j).eval (lookup a))=vs i := by
      intro i
      have eq := (pa_absolute R (q i) (pushRows a lo vs) B).mp (hqs (Q i) (by simp))
      rw [hq, pushRowsExact] at eq
      simpa only [zs,readAssign,evalAssign (lookup a) lo vs _ (boundArg ts .zero _)] using eq
    rw [funext vals]
    simpa only [zs,readAssign] using hp
  · intro h
    let vs : Fin n→Nat := fun i => (g i).eval (fun j => (ts j).eval (lookup a))
    refine ⟨vs,?_ ,?_⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      apply (pa_absolute R (q i) (pushRows a lo vs) B).mpr
      rw [hq,pushRowsExact]
      simp only [zs,readAssign,evalAssign (lookup a) lo vs _ (boundArg ts .zero _),vs]
    · simpa only [zs,readAssign,vs] using h

theorem Defines.prEq {n : Nat} (R : Real) (B : Assignment) (f g : PR n) :
    Defines R B (fun xs => f.eval xs=g.eval xs) := by
  apply (Defines.prValue R B (Aperture.Code.eqIf f g (Aperture.Code.inc .zero) .zero) 1).congr
  intro xs
  rw [Aperture.Code.runEq]
  by_cases h : f.eval xs=g.eval xs <;> simp [h,Aperture.Code.runInc,PR.eval]

theorem Defines.prLt {n : Nat} (R : Real) (B : Assignment) (f g : PR n) :
    Defines R B (fun xs => f.eval xs<g.eval xs) := by
  apply (Defines.prValue R B (Aperture.Code.ltIf f g (Aperture.Code.inc .zero) .zero) 1).congr
  intro xs
  rw [Aperture.Code.runLt]
  by_cases h : f.eval xs<g.eval xs <;> simp [h,Aperture.Code.runInc,PR.eval]

#print axioms Defines.mapPR
#print axioms Defines.ex
#print axioms Defines.all
#print axioms Defines.prGraph
#print axioms Defines.graphMember
end L2Logic.CodedOmega.Arithmetic
