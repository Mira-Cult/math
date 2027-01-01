import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalValues
/-! Capture-free typed renaming and ordinary curried abstraction. These
are syntactic operations on the elementary term language, not a new
higher-type computation primitive. -/
set_option autoImplicit false
namespace Ground.Elementary
abbrev Ren (Γ Δ : List Ty) := ∀ {A}, Var Γ A→Var Δ A

def Ren.under {Γ Δ : List Ty} {A : Ty} (r : Ren Γ Δ) : Ren (A::Γ) (A::Δ) :=
  fun {_} x=>match x with
    | .here=>.here
    | .there i=>.there (r i)

def Term.rename {Γ Δ : List Ty} {A : Ty} (r : Ren Γ Δ) (t : Term Γ A) : Term Δ A :=
  match t with
  | .var x=>.var (r x)
  | .zero=>.zero
  | .succ=>.succ
  | .ask=>.ask
  | .prim f ts=>.prim f (fun i=>(ts i).rename r)
  | .lam b=>.lam (b.rename r.under)
  | .app f a=>.app (f.rename r) (a.rename r)
  | .recN n z s=>.recN (n.rename r) (z.rename r) (s.rename r)

def Pack.rename {Γ Δ xs : List Ty} (r : Ren Γ Δ) : Pack Γ xs→Pack Δ xs
  | .nil=>.nil
  | .cons t ts=>.cons (t.rename r) (rename r ts)

/-- Parameters are pushed from left to right, giving the innermost
de Bruijn context after every argument has been bound. -/
def bindCtx : List Ty→List Ty→List Ty
  | [],Γ=>Γ
  | a::as,Γ=>bindCtx as (a::Γ)

def liftRen (xs : List Ty) (Γ : List Ty) : Ren Γ (bindCtx xs Γ) :=
  fun {A} i=>match xs with
    | []=>i
    | a::as=>liftRen as (a::Γ) (A:=A) (.there i)

def Pack.args (xs Γ : List Ty) : Pack (bindCtx xs Γ) xs :=
  match xs with
  | []=>.nil
  | a::as=>.cons (.var (liftRen as (a::Γ) .here)) (args as (a::Γ))

def Term.abstract {A : Ty} (xs Γ : List Ty) :
    Term (bindCtx xs Γ) A→Term Γ (arrows xs A) :=
  match xs with
  | []=>fun t=>t
  | a::as=>fun t=>.lam (abstract as (a::Γ) t)

def Pack.abstract (xs Γ : List Ty) {ys : List Ty} :
    Pack (bindCtx xs Γ) ys→Pack Γ (ys.map (arrows xs))
  | .nil=>.nil
  | .cons t ts=>.cons (t.abstract xs Γ) (abstract xs Γ ts)

def bindEnv {Γ : List Ty} (xs : List Ty) : DEnv Γ→Values xs→DEnv (bindCtx xs Γ) :=
  match xs with
  | []=>fun e _=>e
  | _::as=>fun e v=>match v with
    | .cons x tail=>bindEnv as (extendD e x) tail

theorem liftRen_den (xs Γ : List Ty) (e : DEnv Γ) (b : Values xs) {A : Ty}
    (i : Var Γ A) : bindEnv xs e b (liftRen xs Γ i)=e i := by
  induction xs generalizing Γ with
  | nil=>rfl
  | cons a as ih=>
    cases b with
    | cons v tail=> exact ih (a::Γ) (extendD e v) tail (.there i)

theorem Term.rename_den {Γ Δ : List Ty} {A : Ty} (r : Ren Γ Δ) (t : Term Γ A)
    (f : Nat→Nat) (e : DEnv Γ) (d : DEnv Δ)
    (h : ∀ {B} (i : Var Γ B), d (r i)=e i) :
    (t.rename r).den f d=t.den f e := by
  induction t generalizing Δ with
  | var i=>exact h i
  | zero=>rfl
  | succ=>rfl
  | ask=>rfl
  | prim p ts ih=>
    simp only [rename,den]
    congr 1
    funext i
    exact ih i r e d h
  | lam b ih=>
    funext v
    exact ih r.under (extendD e v) (extendD d v) (fun {B} i=>match i with
      | .here=>rfl
      | .there j=>h j)
  | app a b ih jh=>simp [rename,den,ih r e d h,jh r e d h]
  | recN n z s ih jh kh=>simp [rename,den,ih r e d h,jh r e d h,kh r e d h]

theorem Pack.rename_den {Γ Δ xs : List Ty} (r : Ren Γ Δ) (a : Pack Γ xs)
    (f : Nat→Nat) (e : DEnv Γ) (d : DEnv Δ)
    (h : ∀ {B} (i : Var Γ B), d (r i)=e i) :
    (a.rename r).den f d=a.den f e := by
  induction a <;> simp_all [rename,den,Term.rename_den]

theorem Pack.args_den (xs Γ : List Ty) (f : Nat→Nat) (e : DEnv Γ) (v : Values xs) :
    (args xs Γ).den f (bindEnv xs e v)=v := by
  induction xs generalizing Γ with
  | nil=>cases v; rfl
  | cons a as ih=>
    cases v with
    | cons x tail=>
      change Values.cons (bindEnv as (extendD e x) tail (liftRen as (a::Γ) .here))
        ((args as (a::Γ)).den f (bindEnv as (extendD e x) tail))=Values.cons x tail
      rw [liftRen_den,ih]
      rfl

theorem Term.abstract_den {A : Ty} (xs Γ : List Ty)
    (t : Term (bindCtx xs Γ) A) (f : Nat→Nat) (e : DEnv Γ) (v : Values xs) :
    Values.callOne xs ((t.abstract xs Γ).den f e) v=t.den f (bindEnv xs e v) := by
  induction xs generalizing Γ with
  | nil=>cases v; rfl
  | cons a as ih=>
    cases v with
    | cons x tail=>exact ih (a::Γ) t (extendD e x) tail

theorem Pack.abstract_den (xs Γ : List Ty) {ys : List Ty}
    (p : Pack (bindCtx xs Γ) ys) (f : Nat→Nat) (e : DEnv Γ) (v : Values xs) :
    Values.call xs ys ((p.abstract xs Γ).den f e) v=p.den f (bindEnv xs e v) := by
  induction p <;> simp_all [abstract,den,Values.call,Term.abstract_den]

#print axioms Term.rename_den
#print axioms Pack.args_den
#print axioms Pack.abstract_den
end Ground.Elementary
