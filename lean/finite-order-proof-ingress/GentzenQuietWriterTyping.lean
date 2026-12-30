import GentzenPureChurchRosser

namespace Aperture.Gentzen.TypedRedexEnvelope.WriterTyping
open Aperture.Pure (S T Locals Value)
open Aperture.Pure.Oracle.EagerPairIngress (QuietValue sourceCeiling)
open Aperture.Pure.Oracle.EagerPairIngress.CostWriter (writer argK funK encode sh3 lifted3)
open Aperture.Pure.Oracle.EagerPairIngress.CostQuotePR (boundCode boundEval)
open Aperture.Bridge (test)
open PureTransport (erase renErase actualBound churchRosser)

inductive SimpleS : List Ty → S → Ty → Type where
  | var {Γ : List Ty} {i : Nat} {A : Ty} : Γ[i]? = some A → SimpleS Γ (.var i) A
  | lam {Γ b A B} : SimpleS (A::Γ) b B → SimpleS Γ (.lam b) (.arr A B)
  | app {Γ f x A B} : SimpleS Γ f (.arr A B) → SimpleS Γ x A → SimpleS Γ (.app f x) B

def vTy : Ty → Ty
  | .atom => .atom
  | .arr a b => .arr (vTy a) (.arr (.arr (vTy b) (.arr .atom .atom)) (.arr .atom .atom))

abbrev Counter := Ty.atom
abbrev Incr := Ty.arr Counter Counter
abbrev Ret (a : Ty) := Ty.arr (vTy a) Incr

variable {Γ Δ : List Ty} {A B : Ty}

def wk {d : Ty} (u : Expr Δ A) : Expr (d::Δ) A :=
  u.ren (r:=Nat.succ) (fun h => h)

theorem wkErase {d : Ty} (u : Expr Δ A) :
    erase (wk (d:=d) u) = Aperture.Pure.shift (erase u) :=
  renErase (r:=Nat.succ) (fun h => h) u

def wk2 {d e : Ty} (u : Expr Δ A) : Expr (d::e::Δ) A := wk (wk u)
theorem wk2Erase {d e : Ty} (u : Expr Δ A) :
    erase (wk2 (d:=d) (e:=e) u) = Aperture.Pure.twice (erase u) := by
  unfold wk2 Aperture.Pure.twice
  rw [wkErase,wkErase]

def wk3 {d e f : Ty} (u : Expr Δ A) : Expr (d::e::f::Δ) A := wk (wk2 u)
theorem wk3Erase {d e f : Ty} (u : Expr Δ A) :
    erase (wk3 (d:=d) (e:=e) (f:=f) u) = sh3 (erase u) := by
  unfold wk3 sh3
  rw [wkErase,wk2Erase]

def Inputs (Γ Δ : List Ty) :=
  ∀ {i : Nat} {a : Ty}, Γ[i]? = some a → Expr Δ (vTy a)
def Represents (ρ : Aperture.Pure.Env) (e : Inputs Γ Δ) :=
  ∀ {i : Nat} {a : Ty} (look : Γ[i]? = some a), erase (e look) = ρ i

def under2 {d e : Ty} (w : Inputs Γ Δ) : Inputs Γ (d::e::Δ) :=
  fun h => wk2 (w h)

theorem under2Era {d e : Ty} {ρ : Aperture.Pure.Env} {w : Inputs Γ Δ}
    (h : Represents ρ w) : Represents (Aperture.Pure.twice ∘ ρ) (under2 (d:=d) (e:=e) w) := by
  intro i a q
  exact (wk2Erase (w q)).trans (congrArg Aperture.Pure.twice (h q))

def under3 (b : Ty) (w : Inputs Γ Δ) : Inputs (A::Γ) (Counter::Ret b::vTy A::Δ) := by
  intro i a h
  cases i with
  | zero =>
    have q : A=a := Option.some.inj h
    subst a
    exact .var (i:=2) rfl
  | succ j => exact wk3 (w (i:=j) h)

theorem under3Era (b : Ty) {ρ : Aperture.Pure.Env} {w : Inputs Γ Δ}
    (h : Represents ρ w) :
    Represents (lifted3 ρ) (under3 (A:=A) b w) := by
  intro i a q
  cases i with
  | zero =>
    have qq : A=a := Option.some.inj q
    subst a
    rfl
  | succ j =>
    exact (wk3Erase (w (i:=j) q)).trans (congrArg sh3 (h (i:=j) q))

def argTyped (g : Expr Δ (vTy (.arr A B))) (k : Expr Δ (Ret B)) (p : Expr Δ Incr) :
    Expr Δ (Ret A) :=
  .lam (.lam (.app (.app (.app (wk2 g) (.var (i:=1) rfl)) (wk2 k))
    (.app (wk2 p) (.var (i:=0) rfl))))

theorem argErase (g : Expr Δ (vTy (.arr A B))) (k : Expr Δ (Ret B)) (p : Expr Δ Incr) :
    erase (argTyped g k p) = argK (erase g) (erase k) (erase p) := by
  have hg := wk2Erase (d:=Counter) (e:=vTy A) g
  simp only [argTyped,argK,erase,wk2Erase]
  exact congrArg (fun (y : T) => T.lam (T.lam
    (.app (.app (.app y (.var 1)) (Aperture.Pure.twice (erase k)))
      (.app (Aperture.Pure.twice (erase p)) (.var 0))))) hg

def typedWriter : {Γ Δ : List Ty} → {m : S} → {A : Ty} →
    SimpleS Γ m A → Inputs Γ Δ → Expr Δ Incr → Expr Δ (Ret A) → Expr Δ Counter → Expr Δ Counter
  | _,_,_,_,.var h,w,p,k,c => .app (.app k (w h)) (.app p c)
  | _,_,_,_,.lam (B:=B) u,w,p,k,c =>
    .app (.app k (.lam (.lam (.lam (typedWriter u (under3 B w) (wk3 p)
      (.var (i:=1) rfl) (.app (wk3 p) (.var (i:=0) rfl))))))) (.app p c)
  | _,_,_,_,.app f a,w,p,k,c =>
    typedWriter f w p (.lam (.lam (typedWriter a (under2 w) (wk2 p)
      (argTyped (.var (i:=1) rfl) (wk2 k) (wk2 p)) (.app (wk2 p) (.var (i:=0) rfl))))) (.app p c)

theorem typedWriterExact {m : S} (D : SimpleS Γ m A)
    {ρ : Aperture.Pure.Env} {w : Inputs Γ Δ} (h : Represents ρ w)
    (p : Expr Δ Incr) (k : Expr Δ (Ret A)) (c : Expr Δ Counter) :
    erase (typedWriter D w p k c) = writer m ρ (erase p) (erase k) (erase c) := by
  induction D generalizing Δ ρ with
  | var look => simp only [typedWriter,erase,writer,h look]
  | lam D ih =>
    simp only [typedWriter,erase,writer]
    rw [ih (under3Era _ h)]
    simp only [wk3Erase,erase]
  | app f a ih jh =>
    change erase (typedWriter f w p (.lam (.lam (typedWriter a (under2 w) (wk2 p)
      (argTyped (.var (i:=1) rfl) (wk2 k) (wk2 p)) (.app (wk2 p) (.var (i:=0) rfl))))) (.app p c)) = _
    rw [ih h]
    simp only [erase,writer]
    rw [jh (under2Era h)]
    simp only [argErase,wk2Erase,erase]

abbrev startScope : List Ty := [Incr, Counter]

def noInputs : Inputs [] Δ := by
  intro i b q
  cases i <;> contradiction

def silentCounter {m : S} (D : SimpleS [] m A) : Expr startScope Counter :=
  typedWriter D noInputs (.var (i:=0) rfl)
    (.lam (.lam (.var (i:=0) rfl))) (.var (i:=1) rfl)

theorem closedExact {m : S} (D : SimpleS [] m A) (ρ : Locals) :
    erase (silentCounter D) =
      writer m (encode (.var 0) ∘ ρ) (.var 0) (.lam (.lam (.var 0))) (.var 1) := by
  unfold silentCounter
  exact typedWriterExact D (fun {i} {_} q => by cases i <;> contradiction) _ _ _

def exactStaticQuote {m : S} (D : SimpleS [] m A) : Nat :=
  let e := silentCounter D
  test boundCode e.maxType e.size

theorem runWithinStaticQuote {m ρ v n} (D : SimpleS [] m A) (r : QuietValue m ρ v n) :
    n ≤ exactStaticQuote D := by
  unfold exactStaticQuote
  rw [boundEval]
  exact actualBound churchRosser r 0 1 _ _ (silentCounter D)
    (closedExact D ρ) (Nat.le_refl _) (Nat.le_refl _)

#print axioms typedWriterExact
#print axioms closedExact
#print axioms runWithinStaticQuote
end Aperture.Gentzen.TypedRedexEnvelope.WriterTyping
