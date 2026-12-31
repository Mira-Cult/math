import OrderTraversal
import NativeAnnotationErasure

/-! Type-erased execution lemmas for the auxiliary tagged traversal.
Erasure retains every ordinary beta/type-beta/query step. The final
lifting theorem transports the same selected replies to actual terms. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderTraversalShape
open NativeQuery.NativeAnnotationErasure

namespace S

def ClosedAt (d : Nat) : Shape → Prop
  | .var i => i<d
  | .lam b => ClosedAt (d+1) b
  | .app a b => ClosedAt d a ∧ ClosedAt d b
  | .gen b | .spec b | .ask b => ClosedAt d b

theorem closedRen {t : Shape} {d e : Nat} (h : ClosedAt d t) (r : Nat → Nat)
    (hr : ∀ i, i<d → r i<e) : ClosedAt e (t.ren r) := by
  induction t generalizing d e r with
  | var i => exact hr _ h
  | lam b ih =>
    apply ih h
    intro i hi; cases i with
    | zero => simp [upRen]
    | succ i => have he := hr i (by omega); simpa [upRen] using Nat.succ_lt_succ he
  | app a b ia ib => exact ⟨ia h.1 r hr,ib h.2 r hr⟩
  | gen b ih => exact ih h r hr
  | spec b ih => exact ih h r hr
  | ask b ih => exact ih h r hr

theorem renClosed {t : Shape} {d : Nat} (h : ClosedAt d t) (r : Nat → Nat)
    (hr : ∀ i, i<d → r i=i) : t.ren r=t := by
  induction t generalizing d r with
  | var i => exact congrArg Shape.var (hr _ h)
  | lam b ih =>
    apply congrArg Shape.lam
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upRen,hr i (by omega)]
  | app a b ia ib => simp [Shape.ren,ia h.1 r hr,ib h.2 r hr]
  | gen b ih => simp [Shape.ren,ih h r hr]
  | spec b ih => simp [Shape.ren,ih h r hr]
  | ask b ih => simp [Shape.ren,ih h r hr]

theorem renClosedZero {t : Shape} (h : ClosedAt 0 t) (r : Nat → Nat) : t.ren r=t :=
  renClosed h r (fun _ h=>False.elim (Nat.not_lt_zero _ h))

theorem closedSub (t : Shape) (d : Nat) (f : Nat → Shape) (hf : ∀ i, ClosedAt d (f i)) : ClosedAt d (t.sub f) := by
  induction t generalizing d f with
  | var i => exact hf i
  | lam b ih =>
    apply ih
    intro i; cases i with
    | zero => simp [Shape.upSub,ClosedAt]
    | succ i => exact closedRen (hf i) (·+1) (fun j hj=>by omega)
  | app a b ia ib => exact ⟨ia d f hf,ib d f hf⟩
  | gen b ih => exact ih d f hf
  | spec b ih => exact ih d f hf
  | ask b ih => exact ih d f hf

theorem closedSubBound {t : Shape} {d e : Nat} (h : ClosedAt d t) (f : Nat → Shape)
    (hf : ∀ i, i<d → ClosedAt e (f i)) : ClosedAt e (t.sub f) := by
  induction t generalizing d e f with
  | var i => exact hf i h
  | lam b ih =>
    apply ih h
    intro i hi; cases i with
    | zero => simp [Shape.upSub,ClosedAt]
    | succ i => exact closedRen (hf i (by omega)) (·+1) (fun j hj=>by omega)
  | app a b ia ib => exact ⟨ia h.1 f hf,ib h.2 f hf⟩
  | gen b ih => exact ih h f hf
  | spec b ih => exact ih h f hf
  | ask b ih => exact ih h f hf

theorem renComp (t : Shape) (r s : Nat → Nat) :
    (t.ren r).ren s=t.ren (fun i=>s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | lam b ih => simp only [Shape.ren,ih]; congr; funext i; cases i <;> rfl
  | app a b ia ib => simp [Shape.ren,ia,ib]
  | gen b ih => simp [Shape.ren,ih]
  | spec b ih => simp [Shape.ren,ih]
  | ask b ih => simp [Shape.ren,ih]

theorem subRen (t : Shape) (r : Nat → Nat) (f : Nat → Shape) :
    (t.ren r).sub f=t.sub (fun i=>f (r i)) := by
  induction t generalizing r f with
  | var => rfl
  | lam b ih => simp only [Shape.ren,Shape.sub,ih]; congr; funext i; cases i <;> rfl
  | app a b ia ib => simp [Shape.ren,Shape.sub,ia,ib]
  | gen b ih => simp [Shape.ren,Shape.sub,ih]
  | spec b ih => simp [Shape.ren,Shape.sub,ih]
  | ask b ih => simp [Shape.ren,Shape.sub,ih]

theorem renSub (t : Shape) (f : Nat → Shape) (r : Nat → Nat) :
    (t.sub f).ren r=t.sub (fun i=>(f i).ren r) := by
  induction t generalizing f r with
  | var => rfl
  | lam b ih =>
    simp only [Shape.ren,Shape.sub,ih]
    congr; funext i; cases i with
    | zero => rfl
    | succ i => simp [Shape.upSub,renComp,upRen]
  | app a b ia ib => simp [Shape.ren,Shape.sub,ia,ib]
  | gen b ih => simp [Shape.ren,Shape.sub,ih]
  | spec b ih => simp [Shape.ren,Shape.sub,ih]
  | ask b ih => simp [Shape.ren,Shape.sub,ih]

theorem subLift (t : Shape) (f : Nat → Shape) :
    (t.ren (·+1)).sub (Shape.upSub f)=(t.sub f).ren (·+1) := by
  rw [subRen,renSub]; rfl

theorem subComp (t : Shape) (f h : Nat → Shape) :
    (t.sub f).sub h=t.sub (fun i=>(f i).sub h) := by
  induction t generalizing f h with
  | var => rfl
  | lam b ih =>
    simp only [Shape.sub,ih]
    congr; funext i; cases i with
    | zero => rfl
    | succ i => exact subLift _ _
  | app a b ia ib => simp [Shape.sub,ia,ib]
  | gen b ih => simp [Shape.sub,ih]
  | spec b ih => simp [Shape.sub,ih]
  | ask b ih => simp [Shape.sub,ih]

theorem subId (t : Shape) : t.sub Shape.var=t := by
  induction t with
  | var => rfl
  | lam b ih =>
    simp [Shape.sub,show Shape.upSub Shape.var=Shape.var by funext i; cases i <;> rfl,ih]
  | app a b ia ib => simp [Shape.sub,ia,ib]
  | gen b ih => simp [Shape.sub,ih]
  | spec b ih => simp [Shape.sub,ih]
  | ask b ih => simp [Shape.sub,ih]

def plug (b a : Shape) : Shape := b.sub (fun | 0=>a | i+1=>.var i)

theorem plugLift (b a : Shape) : plug (b.ren (·+1)) a=b := by
  rw [plug,subRen]; exact subId b

theorem betaSub (b a : Shape) (f : Nat → Shape) :
    plug (b.sub (Shape.upSub f)) a=b.sub (fun | 0=>a | i+1=>f i) := by
  rw [plug,subComp]
  congr; funext i; cases i with
  | zero => rfl
  | succ i => exact plugLift _ _

theorem subClosed {t : Shape} {d : Nat} (h : ClosedAt d t) (f : Nat → Shape)
    (hf : ∀ i, i<d → f i=.var i) : t.sub f=t := by
  induction t generalizing d f with
  | var i => exact hf _ h
  | lam b ih =>
    apply congrArg Shape.lam
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [Shape.upSub,hf i (by omega),Shape.ren]
  | app a b ia ib => simp [Shape.sub,ia h.1 f hf,ib h.2 f hf]
  | gen b ih => simp [Shape.sub,ih h f hf]
  | spec b ih => simp [Shape.sub,ih h f hf]
  | ask b ih => simp [Shape.sub,ih h f hf]

theorem subClosedZero {t : Shape} (h : ClosedAt 0 t) (f : Nat → Shape) : t.sub f=t :=
  subClosed h f (fun _ h=>False.elim (Nat.not_lt_zero _ h))

inductive Value : Shape → Prop where
  | lam (b : Shape) : Value (.lam b)
  | gen (b : Shape) : Value (.gen b)

def num (n : Nat) : Shape := shape (NativeLongAsk.numeral n)

inductive Step : Shape → Option Nat → Shape → Prop where
  | beta {b a} : Value a → Step (.app (.lam b) a) none (plug b a)
  | typeBeta (b : Shape) : Step (.spec (.gen b)) none b
  | reply {f} (n : Nat) : Value f → Step (.ask f) (some n) (.app f (num n))
  | appL {f a f' o} : Step f o f' → Step (.app f a) o (.app f' a)
  | appR {f a a' o} : Value f → Step a o a' → Step (.app f a) o (.app f a')
  | spec {f f' o} : Step f o f' → Step (.spec f) o (.spec f')
  | ask {f f' o} : Step f o f' → Step (.ask f) o (.ask f')

inductive Silent : Shape → Shape → Prop where
  | refl (t : Shape) : Silent t t
  | next {t u v} : Step t none u → Silent u v → Silent t v

theorem Silent.trans {a b c : Shape} (h : Silent a b) (k : Silent b c) : Silent a c := by
  induction h with
  | refl => exact k
  | next hs _ ih => exact .next hs (ih k)

theorem Silent.appL {a b : Shape} (h : Silent a b) (x : Shape) : Silent (.app a x) (.app b x) := by
  induction h with
  | refl => exact .refl _
  | next s _ ih => exact .next (.appL s) ih

theorem Silent.appR {a b f : Shape} (h : Silent a b) (hf : Value f) : Silent (.app f a) (.app f b) := by
  induction h with
  | refl => exact .refl _
  | next s _ ih => exact .next (.appR hf s) ih

theorem Silent.spec {a b : Shape} (h : Silent a b) : Silent (.spec a) (.spec b) := by
  induction h with
  | refl => exact .refl _
  | next s _ ih => exact .next (.spec s) ih

theorem nativeValue {t : Term} {s : Shape} (h : Value s) (e : shape t=s) : NativeLongAsk.Value t := by
  cases h <;> cases t <;> simp_all [shape]
  · exact .lam _ _
  · exact .gen _ _

theorem liftStep {a b : Shape} {o : Option Nat} (h : Step a o b) :
    ∀ t : Term, shape t=a → ∃ u : Term, Selected t o u ∧ shape u=b := by
  induction h with
  | beta hv =>
    intro t e; cases t <;> simp [shape] at e
    case app f x =>
      obtain ⟨ef,ex⟩ := e
      cases f <;> simp [shape] at ef
      case lam A z =>
        refine ⟨_,.beta (nativeValue hv ex),?_⟩
        rw [Term.plug,shapeSub,ef,plug]
        congr; funext i; cases i <;> simp [shape,ex]
  | typeBeta b =>
    intro t e; cases t <;> simp [shape] at e
    case spec f A =>
      cases f <;> simp [shape] at e
      case gen k z => exact ⟨_,.typeBeta _ _ _,(shapeTyPlug _ _).trans e⟩
  | reply n hv =>
    intro t e; cases t <;> simp [shape] at e
    case ask f => exact ⟨_,.reply n (nativeValue hv e),by simp [shape,e,num]⟩
  | appL h ih =>
    intro t e; cases t <;> simp [shape] at e
    case app f x =>
      obtain ⟨ef,ex⟩ := e
      obtain ⟨u,hu,eu⟩ := ih _ ef
      exact ⟨_,.appL hu,by simp [shape,eu,ex]⟩
  | appR hv h ih =>
    intro t e; cases t <;> simp [shape] at e
    case app f x =>
      obtain ⟨ef,ex⟩ := e
      obtain ⟨u,hu,eu⟩ := ih _ ex
      exact ⟨_,.appR (nativeValue hv ef) hu,by simp [shape,eu,ef]⟩
  | spec h ih =>
    intro t e; cases t <;> simp [shape] at e
    case spec f A =>
      obtain ⟨u,hu,eu⟩ := ih _ e
      exact ⟨_,.spec hu,by simp [shape,eu]⟩
  | ask h ih =>
    intro t e; cases t <;> simp [shape] at e
    case ask f =>
      obtain ⟨u,hu,eu⟩ := ih _ e
      exact ⟨_,.ask hu,by simp [shape,eu]⟩

theorem liftSilent {a b : Shape} (h : Silent a b) :
    ∀ t, shape t=a → ∃ u, NativeLazyReceipt.Silent t u ∧ shape u=b := by
  induction h with
  | refl => intro t e; exact ⟨t,.refl _,e⟩
  | next s h ih =>
    intro t e
    obtain ⟨v,hv,ev⟩ := liftStep s t e
    obtain ⟨u,hu,eu⟩ := ih v ev
    exact ⟨u,.step hv hu,eu⟩

#print axioms betaSub
#print axioms liftStep
#print axioms liftSilent
end S
end NativeLongAsk.OrderTraversalShape
