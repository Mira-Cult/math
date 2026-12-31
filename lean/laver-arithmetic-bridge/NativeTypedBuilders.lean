import AddressedTypeConversion

/-! Small executable constructors for actual NativeLongAsk terms with
their source-calculus typing derivations. No existential proof search
occurs in these combinators. -/
namespace NativeQuery.NativeTypedBuilders
open NativeQuery.AddressedTypeTranslation NativeQuery.AddressedTypeConversion
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty CN upRen levelKind)
abbrev KCtx := Nat → Nat

def Renames (Γ Δ : List Ty) (r : Nat → Nat) :=
  ∀ i a, Γ[i]?=some a → Δ[r i]?=some a

theorem renameTyped {k : Nat} {ctx : KCtx} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd k ctx Γ t a) (Δ : List Ty) (r : Nat → Nat)
    (hr : Renames Γ Δ r) : RawTypedFwd k ctx Δ (t.ren r) a := by
  induction h generalizing Δ r with
  | var e => exact .var (hr _ _ e)
  | lam hA ht ih =>
    refine .lam hA (ih (_::Δ) _ ?_)
    intro i a e
    cases i with
    | zero => exact e
    | succ i => exact hr _ _ e
  | app f x ihf ihx => exact .app (ihf _ _ hr) (ihx _ _ hr)
  | gen h t ih =>
    rename_i ctx Γ n b m
    refine .gen h (ih (Δ.map (fun a => a.ren (·+1))) r ?_)
    intro i a ha
    rw [List.getElem?_map] at ha ⊢
    cases e : Γ[i]? with
    | none => simp [e] at ha
    | some b =>
      simp [e] at ha
      rw [hr _ _ e]
      exact congrArg some ha
  | spec f x ih => exact .spec (ih _ _ hr) x
  | ask f ih => exact .ask (ih _ _ hr)
  | conv t c ih => exact .conv (ih _ _ hr) c

structure Tm (g : Nat) (κ : List Nat) (Γ : List Ty) (a : Ty) where
  term : Term
  typed : RawTypedFwd (g+2) (context g κ) Γ term a

variable {g : Nat} {κ : List Nat} {Γ Δ : List Ty} {a b : Ty}

def Tm.var (i : Nat) (h : Γ[i]? = some a) : Tm g κ Γ a := ⟨.var i,.var h⟩
def Tm.lam (h : RawLongTy (g+2) (context g κ) a 0) (x : Tm g κ (a::Γ) b) :
    Tm g κ Γ (.arr a b) := ⟨.lam a x.term,.lam h x.typed⟩
def Tm.app (f : Tm g κ Γ (.arr a b)) (x : Tm g κ Γ a) : Tm g κ Γ b :=
  ⟨.app f.term x.term,.app f.typed x.typed⟩
def Tm.conv (x : Tm g κ Γ a) (e : RawTyFwd a b) : Tm g κ Γ b := ⟨x.term,.conv x.typed e⟩
def Tm.rename (x : Tm g κ Γ a) (r : Nat → Nat) (h : Renames Γ Δ r) : Tm g κ Δ a :=
  ⟨x.term.ren r,renameTyped x.typed _ _ h⟩
def Tm.weak (x : Tm g κ Γ a) (b : Ty) : Tm g κ (b::Γ) a :=
  x.rename (·+1) (by intro i a e; exact e)

def Tm.gen (j : Nat) (hj : j ≤ g)
    (x : Tm g (j::κ) (Γ.map (fun a => a.ren (·+1))) a) :
    Tm g κ Γ (.all (levelKind j) a) where
  term := .gen (levelKind j) x.term
  typed := .gen (kindAdmitted _ _ hj) (by rw [←contextCons]; exact x.typed)

def Tm.spec (j : Nat) (x : Tm g κ Γ (.all (levelKind j) a)) (b : Ty)
    (hb : RawLongTy (g+2) (context g κ) b j) : Tm g κ Γ (a.plug b) :=
  ⟨.spec x.term b,.spec x.typed hb⟩

def Tm.ask (x : Tm g κ Γ (.arr CN a)) : Tm g κ Γ a :=
  ⟨.ask x.term,.ask x.typed⟩

def C (a : Ty) := Ty.arr a (.arr CN CN)

theorem cKind (ha : RawLongTy (g+2) (context g κ) a 0) :
    RawLongTy (g+2) (context g κ) (C a) 0 :=
  .arr ha (.arr (cnKind _ _) (cnKind _ _))

/-- The executable η of the paper, with genuine source typing. -/
def eta (v : Tm g κ Γ a) (ha : RawLongTy (g+2) (context g κ) a 0) :
    Tm g κ Γ (M a) :=
  Tm.lam (cnKind _ _) (Tm.lam (cKind ha)
    (Tm.app (Tm.app (Tm.var 0 rfl) ((v.weak CN).weak (C a))) (Tm.var 1 rfl)))

/-- The executable bind of the paper. Every private continuation is
represented as a term lambda, rather than an abstract function. -/
def bind (m : Tm g κ Γ (M a)) (f : Tm g κ Γ (.arr a (M b)))
    (ha : RawLongTy (g+2) (context g κ) a 0)
    (hb : RawLongTy (g+2) (context g κ) b 0) : Tm g κ Γ (M b) :=
  Tm.lam (cnKind _ _) (Tm.lam (cKind hb)
    (Tm.app (Tm.app ((m.weak CN).weak (C b)) (Tm.var 1 rfl))
      (Tm.lam ha (Tm.lam (cnKind _ _)
        (Tm.app (Tm.app
          (Tm.app ((((f.weak CN).weak (C b)).weak a).weak CN) (Tm.var 1 rfl))
          (Tm.var 0 rfl)) (Tm.var 2 rfl))))))

#print axioms renameTyped
#print axioms eta
#print axioms bind
end NativeQuery.NativeTypedBuilders
