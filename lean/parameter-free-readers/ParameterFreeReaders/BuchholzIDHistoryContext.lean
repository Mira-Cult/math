import ParameterFreeReaders.BuchholzIDTraversalWF

namespace ParameterFreeReaders.Buchholz.ID

/-- The first accessibility row is exactly
∀ y (¬ R(y,x) ∨ P(y)). Its arithmetic relation is a literal symbol. -/
def accessibilityOperator (r : Nat) : Formula :=
  .all (.disj (.arith r [.var 0,.var 1] false) (.row 0 (.var 0) true))

def pointAtom (x : Nat) : Formula := .row 0 (.num x) true

def closureUniversal (r x : Nat) : Formula :=
  .all (.disj (.arith r [.var 0,.num x] false) (.row 0 (.var 0) true))

def closureClause (r x y : Nat) : Formula :=
  .disj (.arith r [.num y,.num x] false) (pointAtom y)

theorem accessibilityAt (r x : Nat) :
    (accessibilityOperator r).at (.num x)=closureUniversal r x := rfl

theorem closureClauseAt (r x y : Nat) :
    (Formula.disj (.arith r [.var 0,.num x] false) (.row 0 (.var 0) true)).at (.num y)=closureClause r x y := rfl

def HistoryValid (truth : Nat → List Nat → Bool) (r : Nat) (xs : List Nat) : Prop :=
  ∀ i x y,xs[i]?=some x → xs[i+1]?=some y → truth r [y,x]=true

/-- Marked path contexts. An uninstantiated closure universal is
recorded by its originating path point. A clause is admitted only
for an actual adjacent pair. All other formulas are false arithmetic
literals. There is no semantic assertion that P is false. -/
inductive Marked (truth : Nat → List Nat → Bool) (r : Nat) (xs : List Nat) : Formula → Prop where
  | literal (s : Nat) (args : List NTerm) (b : Bool)
      (h : truth s (args.map (NTerm.eval (fun _=>0)))≠b) :
      Marked truth r xs (.arith s args b)
  | point (x : Nat) (h : x∈xs) : Marked truth r xs (pointAtom x)
  | universal (x : Nat) (h : x∈xs) : Marked truth r xs (closureUniversal r x)
  | clause (i x y : Nat) (hx : xs[i]?=some x) (hy : xs[i+1]?=some y) :
      Marked truth r xs (closureClause r x y)

def MarkedSequent (truth : Nat → List Nat → Bool) (r : Nat) (xs : List Nat) (Γ : Sequent) : Prop :=
  ∀ p∈Γ,Marked truth r xs p

theorem MarkedSequent.sub {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {Γ Δ : Sequent} (h : MarkedSequent truth r xs Γ) (hs : Δ.Sub Γ) :
    MarkedSequent truth r xs Δ := fun p hp=>h p (hs p hp)

theorem MarkedSequent.append {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {Γ Δ : Sequent} (h : MarkedSequent truth r xs Γ) (g : MarkedSequent truth r xs Δ) :
    MarkedSequent truth r xs (Γ++Δ) := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact h p hp
  · exact g p hp

theorem MarkedSequent.single {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {p : Formula} (h : Marked truth r xs p) : MarkedSequent truth r xs [p] := by
  intro a ha
  have he := List.mem_singleton.mp ha; subst a
  exact h

theorem Marked.row {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {i : Nat} {t : NTerm} {b : Bool} (h : Marked truth r xs (.row i t b)) :
    i=0 ∧ b=true ∧ ∃ x∈xs,t=.num x := by
  cases h with
  | point x hx => exact ⟨rfl,rfl,x,hx,rfl⟩

theorem Marked.arith {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {s : Nat} {args : List NTerm} {b : Bool} (h : Marked truth r xs (.arith s args b)) :
    truth s (args.map (NTerm.eval (fun _=>0)))≠b := by
  cases h with
  | literal _ _ _ h => exact h

theorem Marked.univ {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A : Formula} (h : Marked truth r xs (.all A)) :
    ∃ x∈xs,A=.disj (.arith r [.var 0,.num x] false) (.row 0 (.var 0) true) := by
  cases h with
  | universal x hx => exact ⟨x,hx,rfl⟩

theorem Marked.disj {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A D : Formula} (h : Marked truth r xs (.disj A D)) :
    ∃ i x y,xs[i]?=some x ∧ xs[i+1]?=some y ∧
      A=.arith r [.num y,.num x] false ∧ D=pointAtom y := by
  cases h with
  | clause i x y hx hy => exact ⟨i,x,y,hx,hy,rfl,rfl⟩

theorem Marked.disjMinor {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A D : Formula} (hx : HistoryValid truth r xs) (h : Marked truth r xs (.disj A D))
    (b : Bool) : Marked truth r xs (if b then D else A) := by
  obtain ⟨i,x,y,hx',hy,rfl,rfl⟩ := h.disj
  cases b
  · exact .literal _ _ _ (by have he := hx i x y hx' hy; simp [NTerm.eval,he])
  · exact .point y (List.mem_of_getElem? hy)

theorem Marked.noAx {B : Bank} {truth : Nat → List Nat → Bool} {r : Nat}
    {xs : List Nat} {Γ : Sequent} (h : MarkedSequent truth r xs Γ)
    (hv : LogicalValid B truth (.ax Γ)) : False := by
  rcases hv with ⟨A,ha,hn,hr⟩|⟨s,args,b,hm,ht⟩
  · cases A with
    | arith s args b =>
      have h₁ := Marked.arith (h _ ha)
      have h₂ := Marked.arith (h _ hn)
      cases b <;> cases he : truth s (args.map (NTerm.eval (fun _=>0))) <;> simp_all
    | row i t b =>
      have h₁ := Marked.row (h _ ha)
      have h₂ := Marked.row (h _ hn)
      cases b <;> simp_all
    | _ => simp [Formula.rank] at hr
  · exact (h _ hm).arith (ht (fun _=>0))

def decodeUniversal : Formula → Option Nat
  | .disj (.arith _ [.var 0,.num x] false) (.row 0 (.var 0) true) => some x
  | _ => none

theorem Marked.decodeUniversal {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A : Formula} (h : Marked truth r xs (.all A)) :
    ∃ x∈xs,decodeUniversal A=some x := by
  obtain ⟨x,hx,rfl⟩ := h.univ
  exact ⟨x,hx,rfl⟩

theorem Marked.decodeUniversalExact {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A : Formula} {x : Nat} (h : Marked truth r xs (.all A))
    (he : ID.decodeUniversal A=some x) :
    x∈xs ∧ A=.disj (.arith r [.var 0,.num x] false) (.row 0 (.var 0) true) := by
  obtain ⟨y,hy,rfl⟩ := h.univ
  have h' : y=x := Option.some.inj he
  subst x
  exact ⟨hy,rfl⟩

/-- Fixed rule for the next numerical proof index. At a closure
universal use the first occurrence of its origin in the supplied path;
absence of its next point is precisely suspension. -/
def historyPlan (truth : Nat → List Nat → Bool) (xs : List Nat) : Exposure → Option Nat
  | .ax _ | .high .. => none
  | .rep _ => some 0
  | .ordinary (.all A) _ =>
    match decodeUniversal A with
    | none => none
    | some x => xs[xs.idxOf x+1]?
  | .ordinary (.cut (.arith s args b)) _ =>
    some (if truth s (args.map (NTerm.eval (fun _=>0)))=b then 1 else 0)
  | .ordinary _ _ => some 0

#print axioms Marked.noAx
#print axioms Marked.disjMinor
#print axioms Marked.decodeUniversalExact

end ParameterFreeReaders.Buchholz.ID
