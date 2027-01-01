import ParameterFreeReadersPhysical.Typing

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
open Aperture.Tier
open Aperture.Tier.Factor (P factor kappa mark)
set_option autoImplicit false

/-- Proof-erased counterpart of actual ordinary typing inference. It
computes the exact old factor syntax directly; the theorem below
connects it to the dependent derivation returned by inferFast. -/
def inferFactor (names : List Nat) (Γ : List Aperture.Tier.Ty) : IR→Option (Aperture.Tier.Ty × P)
  | .var i a=>do
    let k ← findName i names
    if Γ[k]?=some a.view then some (a.view,.var k) else none
  | .lam i a t=>do
    let (b,p) ← inferFactor (i::names) (a.view::Γ) t
    pure (.arr a.view b,.lam p)
  | .app f x=>do
    match ← inferFactor names Γ f with
    | (.arr u b,p)=>do
      let (c,v) ← inferFactor names Γ x
      if c=u then some (b,.app p v) else none
    | _=>none
  | .gen _ t=>do
    let (a,p) ← inferFactor names (Γ.map (rename (bump 0))) t
    pure (.all 0 a,.gen 0 p)
  | .spec t a=>do
    match ← inferFactor names Γ t with
    | (.all j b,p)=>some (inst j 0 a.view b,.app (kappa j a.view b false) (.seal p (mark j 0 b)))
    | _=>none
  | .port t=>do
    let (a,p) ← inferFactor names Γ t
    if a=.arr Aperture.Tier.N .ground then some (.ground,.q p) else none
  | .endMark=>some (.ground,.z)
  | _=>none

def forgetDeriv {Γ : List Aperture.Tier.Ty} (x : Inferred Γ) : Aperture.Tier.Ty × P := (x.1,Aperture.Tier.Factor.factor x.2.2)

theorem inferFactorExact (t : IR) (names : List Nat) (Γ : List Aperture.Tier.Ty) :
    (inferFast names Γ t).map forgetDeriv = inferFactor names Γ t := by
  induction t generalizing names Γ with
  | var i a=>
    simp only [inferFast,inferFactor]
    cases h : findName i names with
    | none=>rfl
    | some k=>
      simp only [Option.bind,bind]
      split <;> simp_all [forgetDeriv,Aperture.Tier.Factor.factor]
  | lam i a t ih=>
    simp only [inferFast,inferFactor,←ih]
    cases inferFast (i::names) (a.view::Γ) t with
    | none=>rfl
    | some w=>cases w with | mk b m=>cases m; rfl
  | app f x ih ik=>
    simp only [inferFast,inferFactor,←ih,←ik]
    cases inferFast names Γ f with
    | none=>rfl
    | some w=>
      obtain ⟨a,m,p⟩:=w
      cases a <;> try rfl
      rename_i u b
      cases inferFast names Γ x with
      | none=>rfl
      | some w=>
        obtain ⟨c,v,e⟩:=w
        by_cases h : c=u
        · subst c; simp [forgetDeriv,Aperture.Tier.Factor.factor]
        · simp [forgetDeriv,h]
  | gen s t ih=>
    simp only [inferFast,inferFactor,←ih]
    cases inferFast names (Γ.map (rename (bump 0))) t with
    | none=>rfl
    | some w=>obtain ⟨a,m,p⟩:=w; rfl
  | spec t a ih=>
    simp only [inferFast,inferFactor,←ih]
    cases inferFast names Γ t with
    | none=>rfl
    | some w=>obtain ⟨b,m,p⟩:=w; cases b <;> rfl
  | port t ih=>
    simp only [inferFast,inferFactor,←ih]
    cases inferFast names Γ t with
    | none=>rfl
    | some w=>
      obtain ⟨a,m,p⟩:=w
      by_cases h : a=.arr Aperture.Tier.N .ground
      · subst a; rfl
      · simp [forgetDeriv,h]
  | _=>rfl

def compileFactor (t : IR) : Option P := do
  let (a,p) ← inferFactor [] [] (translated t)
  if a=.ground then some p else none

theorem compileFactorExact (t : IR) :
    (typedCompiledFast t).map (fun x=>Aperture.Tier.Factor.factor x.2) = compileFactor t := by
  unfold typedCompiledFast compileFactor
  rw [←inferFactorExact]
  cases inferFast [] [] (translated t) with
  | none=>rfl
  | some w=>
    obtain ⟨a,m,e⟩:=w
    by_cases h : a=.ground
    · subst a; rfl
    · simp [forgetDeriv,h]

#print axioms inferFactorExact
#print axioms compileFactorExact
end ParameterFreeReaders.PhysicalPlacement
