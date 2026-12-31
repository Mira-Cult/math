import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTypes
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes

/-- Actual pure finite-kind term, with grade and open contexts checked. -/
structure Tm (g : Nat) (Δ : List Kind) (Γ : List Ty) (a : Ty) where
  term : Term
  typed : GTyped g Δ Γ term a
  pure : Pure term

variable {g : Nat} {Δ : List Kind} {Γ Θ : List Ty} {a b : Ty}

def Tm.var (i : Nat) (h : Γ[i]? = some a) (ha : Graded g Δ a .star) : Tm g Δ Γ a :=
  ⟨.var i,.var h ha,.var i⟩
def Tm.lam (ha : Graded g Δ a .star) (t : Tm g Δ (a::Γ) b) : Tm g Δ Γ (.arr a b) :=
  ⟨.lam a t.term,.lam ha t.typed,.lam t.pure⟩
def Tm.app (f : Tm g Δ Γ (.arr a b)) (x : Tm g Δ Γ a) : Tm g Δ Γ b :=
  ⟨.app f.term x.term,.app f.typed x.typed,.app f.pure x.pure⟩
def Tm.rename (t : Tm g Δ Γ a) (r : Nat → Nat)
    (h : ∀ i A, Γ[i]? = some A → Θ[r i]? = some A) : Tm g Δ Θ a :=
  ⟨t.term.ren r,t.typed.ren r h,pureRen t.pure r⟩
def Tm.weak (t : Tm g Δ Γ a) (c : Ty) : Tm g Δ (c::Γ) a :=
  t.rename (·+1) (fun _ _ h => h)
def Tm.weakType (t : Tm g Δ Γ a) (k : Kind) :
    Tm g (k::Δ) (Γ.map (fun x => x.ren (·+1))) (a.ren (·+1)) :=
  ⟨t.term.tyRen (·+1),t.typed.tyRen (·+1) (fun _ _ h => h),pureTyRen t.pure _⟩
def Tm.gen (t : Tm g (.star::Δ) (Γ.map (fun x => x.ren (·+1))) a) :
    Tm g Δ Γ (.all .star a) := ⟨.gen .star t.term,.gen (allowedStar g) t.typed,.gen t.pure⟩
def Tm.spec (t : Tm g Δ Γ (.all .star a)) (c : Ty) (hc : Graded g Δ c .star) :
    Tm g Δ Γ (a.plug c) := ⟨.spec t.term c,.spec t.typed hc,.spec t.pure⟩

def Tm.cast (t : Tm g Δ Γ a) (h : a = b) : Tm g Δ Γ b := h ▸ t

theorem varZeroG (g : Nat) (Δ : List Kind) : Graded g (.star::Δ) (.var 0) .star :=
  .var rfl (allowedStar g)

/-- A heterogeneous finite roster; field values are checked terms, not
    untyped functions assumed to have the declared interface. -/
inductive Values (g : Nat) (Δ : List Kind) (Γ : List Ty) : List Ty → Type where
  | nil : Values g Δ Γ []
  | cons {a l} : Tm g Δ Γ a → Values g Δ Γ l → Values g Δ Γ (a::l)

def Values.apply {l : List Ty} (xs : Values g Δ Γ l) (f : Tm g Δ Γ (arrows l b)) : Tm g Δ Γ b :=
  match xs with
  | .nil => f
  | .cons x xs => xs.apply (f.app x)

def Values.weakType {l : List Ty} (xs : Values g Δ Γ l) :
    Values g (.star::Δ) (Γ.map (fun x => x.ren (·+1))) (l.map (fun x => x.ren (·+1))) :=
  match xs with
  | .nil => .nil
  | .cons x xs => .cons (x.weakType .star) xs.weakType

def Values.weak {l : List Ty} (xs : Values g Δ Γ l) (c : Ty) : Values g Δ (c::Γ) l :=
  match xs with
  | .nil => .nil
  | .cons x xs => .cons (x.weak c) (xs.weak c)

def mkRecord {l : List Ty} (xs : Values g Δ Γ l) (h : ∀ a ∈ l, Graded g Δ a .star) :
    Tm g Δ Γ (record l) := by
  let H := arrows (l.map (fun x => x.ren (·+1))) (.var 0)
  have hH : Graded g (.star::Δ) H .star := arrowsG
    (by intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact (h c hc).weak .star)
    (varZeroG g Δ)
  exact Tm.gen (Tm.lam hH ((xs.weakType.weak H).apply (Tm.var 0 rfl hH)))

theorem recordPlug (l : List Ty) (b : Ty) :
    (Ty.arr (arrows (l.map (fun x => x.ren (·+1))) (.var 0)) (.var 0)).plug b =
      .arr (arrows l b) b := by
  suffices h : (arrows (l.map (fun x => x.ren (·+1))) (.var 0)).plug b = arrows l b by
    exact congrArg (fun x => Ty.arr x b) h
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Ty.arr ((a.ren (·+1)).plug b) ((arrows (l.map (fun x => x.ren (·+1))) (.var 0)).plug b) = _
    rw [Ty.plug_lift,ih]; rfl

/-- Explicit position witness for projection; no default or partial indexing. -/
inductive Field : List Ty → Ty → Type where
  | first (a : Ty) (l : List Ty) : Field (a::l) a
  | next {a b l} : Field l b → Field (a::l) b

def constArrows {Γ : List Ty} (t : Tm g Δ Γ b) (l : List Ty) (h : ∀ a ∈ l, Graded g Δ a .star) :
    Tm g Δ Γ (arrows l b) :=
  match l with
  | [] => t
  | a::l => Tm.lam (h a (by simp)) (constArrows (t.weak a) l (fun b hb => h b (List.mem_cons_of_mem _ hb)))

def fieldHandler {Γ : List Ty} {a : Ty} {l : List Ty} (j : Field l a) (h : ∀ b ∈ l, Graded g Δ b .star) :
    Tm g Δ Γ (arrows l a) :=
  match j with
  | .first b l => Tm.lam (h b (by simp))
      (constArrows (Tm.var 0 rfl (h b (by simp))) l (fun c hc => h c (List.mem_cons_of_mem _ hc)))
  | .next j => Tm.lam (h _ (by simp)) (fieldHandler j (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem Field.member {l : List Ty} (j : Field l a) : a ∈ l :=
  match j with
  | .first _ _ => List.mem_cons_self
  | .next j => List.mem_cons_of_mem _ j.member

def project {l : List Ty} (r : Tm g Δ Γ (record l)) (j : Field l a)
    (h : ∀ b ∈ l, Graded g Δ b .star) : Tm g Δ Γ a :=
  ((r.spec a (h a j.member)).cast (recordPlug l a)).app (fieldHandler j h)

#print axioms mkRecord
#print axioms project
end NativeLongAsk.IterativeCollapseTerms
