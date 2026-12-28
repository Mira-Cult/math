import GradedClocks.Internal.ApertureOracleSim
import GradedClocks.Internal.ApertureOracleType

namespace Aperture.Pure.Oracle
open Syntax (Proper Argument normalize)
open Online

def IsValue : E → Prop
  | .ret _ | .lam _ | .zero => True
  | _ => False

def raw : E → S
  | .ret i => .var i
  | .lam b => .lam (compile b)
  | _ => Online.zero

inductive Check : List Proper → E → Proper → Type where
  | ret {Γ : List Proper} {i a} : Γ[i]? = some a → Check Γ (.ret i) a
  | lam {Γ m a b} : Check (a::Γ) m b → Check Γ (.lam m) (.arr a b)
  | zero {Γ} : Check Γ .zero .ground
  | succ {Γ : List Proper} {i} : Γ[i]? = some .ground → Check Γ (.succ i) .ground
  | call {Γ : List Proper} {i j a b} : Γ[i]? = some (.arr a b) → Γ[j]? = some a →
      Check Γ (.call i j) b
  | bind {Γ m b a c} : Check Γ m a → Check (a::Γ) b c → Check Γ (.bind m b) c
  | recN {Γ : List Proper} {i j l a} : Γ[i]? = some a →
      Γ[j]? = some (.arr .ground (.arr a a)) → Γ[l]? = some .ground → Check Γ (.recN i j l) a
  | gen {Γ : List Proper} {op m a} : IsValue m → Check (Γ.map (bump op)) m a →
      Check Γ m (.all op a)
  -- Name a non-value with bind before specializing its result.
  | spec {Γ m a} (x : Argument) : IsValue m → Check Γ m (.all x.operator a) →
      Check Γ m (normalize x a)

structure Translated (Γ : List Proper) (m : E) (a : Proper) where
  code : CBV (Γ.map Ty) (compile m) (M (Ty a))
  value : IsValue m → CBV (Γ.map Ty) (raw m) (Ty a)

variable {Γ : List Proper} {m : E} {a : Proper}

def fromValue (v : IsValue m) (d : CBV (Γ.map Ty) (raw m) (Ty a)) : Translated Γ m a :=
  ⟨by
    have e : compile m = .app pureK (raw m) := by cases m <;> first | rfl | contradiction
    rw [e]; exact returnTyped d,fun _ => d⟩

theorem lookupTy {i : Nat} (h : Γ[i]? = some a) : (Γ.map Ty)[i]? = some (Ty a) := by
  rw [List.getElem?_map,h]; rfl

theorem bumpTy (Γ : List Proper) (op : Bool) :
    (Γ.map Ty).map (bump op) = (Γ.map (bump op)).map Ty := by
  simp only [List.map_map]
  congr 1
  funext a
  exact (tyWeak _ _ _ _ a).symm

def Check.translate {Γ m a} (d : Check Γ m a) : Translated Γ m a := by
  match d with
  | .ret e => exact fromValue (by trivial) (.var (lookupTy e))
  | .lam b => exact fromValue (by trivial) (.lam b.translate.code)
  | .zero => exact fromValue (by trivial) (zeroTyped _)
  | .succ e => exact ⟨returnTyped (.app (succTyped _) (.var (lookupTy e))),fun h => False.elim h⟩
  | .call f x => exact ⟨.app (.var (lookupTy f)) (.var (lookupTy x)),fun h => False.elim h⟩
  | .bind p q => exact ⟨seqTyped p.translate.code (.lam q.translate.code),fun h => False.elim h⟩
  | .recN z h n =>
    exact ⟨.app (.app (.app (recTyped _ _) (.var (lookupTy z))) (.var (lookupTy h)))
      (.var (lookupTy n)),fun g => False.elim g⟩
  | .gen v b =>
    apply fromValue v
    apply CBV.gen
    · cases m <;> first | trivial | contradiction
    · rw [bumpTy]
      exact b.translate.value v
  | .spec x v b =>
    apply fromValue v
    rw [tyNorm]
    apply CBV.spec
    have h := b.translate.value v
    cases x <;> exact h

structure Program (q : Addressed.Query) where
  term : E
  typed : Check [.arr .ground .ground] term .ground
  runs : Eval (.run term initial) (result q)

def Program.online {q} (w : Program q) : Online.Witness q where
  term := compile w.term
  typed := w.typed.translate.code
  realizes _ _ _ hr := realizes w.runs hr

end Aperture.Pure.Oracle
