import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalMatrix
/-! Separate value-level semantics for functional tuples, with exact
application and coordinate splitting. The witness/counterexample
types are meaningful without a proof or an implementation. -/
set_option autoImplicit false
namespace Ground.Elementary
inductive Values : List Ty→Type where
  | nil : Values []
  | cons {A As} : Denote A→Values As→Values (A::As)

def Values.append {xs ys : List Ty} : Values xs→Values ys→Values (xs++ys)
  | .nil,b=>b
  | .cons a as,b=>.cons a (as.append b)

def Values.split (xs : List Ty) {ys : List Ty} : Values (xs++ys)→Values xs×Values ys :=
  match xs with
  | []=>fun p=>(.nil,p)
  | _::as=>fun p=>match p with
    | .cons t ts=>let x:=split as ts;(.cons t x.1,x.2)

def Values.callOne {A : Ty} (xs : List Ty) :
    Denote (arrows xs A)→Values xs→Denote A :=
  match xs with
  | []=>fun f _=>f
  | _::as=>fun f x=>match x with
    | .cons t ts=>callOne as (f t) ts

def Values.call (xs ys : List Ty) : Values (ys.map (arrows xs))→Values xs→Values ys :=
  match ys with
  | []=>fun _ _=>.nil
  | _::as=>fun f x=>match f with
    | .cons t ts=>.cons (callOne xs t x) (call xs as ts x)

def Pack.den {Γ : List Ty} {xs : List Ty} (f : Nat→Nat) (e : DEnv Γ) :
    Pack Γ xs→Values xs
  | .nil=>.nil
  | .cons t ts=>.cons (t.den f e) (den f e ts)

theorem Pack.den_append {Γ : List Ty} {xs ys : List Ty}
    (f : Nat→Nat) (e : DEnv Γ) (a : Pack Γ xs) (b : Pack Γ ys) :
    (a.append b).den f e=(a.den f e).append (b.den f e) := by
  induction a <;> simp_all [append,den,Values.append]

theorem Pack.den_split {Γ : List Ty} (xs : List Ty) {ys : List Ty}
    (f : Nat→Nat) (e : DEnv Γ) (a : Pack Γ (xs++ys)) :
    ((a.split xs).1.den f e,(a.split xs).2.den f e)=
      (a.den f e).split xs := by
  induction xs with
  | nil=>rfl
  | cons t ts ih=>
    cases a with
    | cons t a=>
      simp only [split,den,Values.split]
      have h:=ih a
      exact Prod.ext (congrArg (Values.cons (t.den f e)) (congrArg Prod.fst h)) (congrArg (fun z : Values ts × Values ys => z.2) h)

theorem Pack.den_callOne {Γ : List Ty} {A : Ty} (xs : List Ty)
    (f : Nat→Nat) (e : DEnv Γ) (t : Term Γ (arrows xs A)) (a : Pack Γ xs) :
    (callOne xs t a).den f e=Values.callOne xs (t.den f e) (a.den f e) := by
  induction xs with
  | nil=>cases a; rfl
  | cons ty ts ih=>
    cases a with
    | cons h tail=>exact ih (.app t h) tail

theorem Pack.den_call {Γ : List Ty} (xs ys : List Ty)
    (f : Nat→Nat) (e : DEnv Γ) (t : Pack Γ (ys.map (arrows xs))) (a : Pack Γ xs) :
    (call xs ys t a).den f e=Values.call xs ys (t.den f e) (a.den f e) := by
  induction ys with
  | nil=>rfl
  | cons ty ts ih=>
    cases t with
    | cons t rest=>
      simp only [call,den,Values.call]
      rw [den_callOne,ih]

#print axioms Pack.den_callOne
#print axioms Pack.den_call
end Ground.Elementary
