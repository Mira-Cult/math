import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryFunctions
/-! Finite heterogeneous tuples of elementary functional terms. Products
are metasyntactic tuples, and all function spaces are curried arrows:
no higher-result recursor, product evaluator or new primitive is needed. -/
set_option autoImplicit false
namespace Ground.Elementary

def arrows : List Ty→Ty→Ty
  | [],A=>A
  | a::as,A=>.arr a (arrows as A)

inductive Pack (Γ : List Ty) : List Ty→Type where
  | nil : Pack Γ []
  | cons {A As} : Term Γ A→Pack Γ As→Pack Γ (A::As)

def Pack.append {Γ : List Ty} {xs ys : List Ty} : Pack Γ xs→Pack Γ ys→Pack Γ (xs++ys)
  | .nil,b=>b
  | .cons t a,b=>.cons t (a.append b)

def Pack.split {Γ : List Ty} (xs : List Ty) {ys : List Ty} :
    Pack Γ (xs++ys)→Pack Γ xs×Pack Γ ys :=
  match xs with
  | []=>fun p=>(.nil,p)
  | _::as=>fun p=>match p with
    | .cons t ts=>let x:=split as ts;(.cons t x.1,x.2)

def Pack.callOne {Γ : List Ty} {A : Ty} (xs : List Ty) :
    Term Γ (arrows xs A)→Pack Γ xs→Term Γ A :=
  match xs with
  | []=>fun f _=>f
  | _::as=>fun f x=>match x with
    | .cons t ts=>callOne as (.app f t) ts

def Pack.call {Γ : List Ty} (xs ys : List Ty) :
    Pack Γ (ys.map (arrows xs))→Pack Γ xs→Pack Γ ys :=
  match ys with
  | []=>fun _ _=>.nil
  | _::as=>fun f x=>match f with
    | .cons t ts=>.cons (callOne xs t x) (call xs as ts x)

def Pack.one {Γ : List Ty} {A : Ty} (t : Term Γ A) : Pack Γ [A] :=
  .cons t .nil

#print axioms Pack.append
#print axioms Pack.split
#print axioms Pack.callOne
#print axioms Pack.call
end Ground.Elementary
