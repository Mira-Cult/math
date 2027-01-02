import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderTypes
import ArrowFloorUpper.PhysicalTermBounds
import InfinitaryTyped.Bound

namespace ParameterFreeReaders.ZeroReader
open ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.InfinitaryTyped
open Ordinal
open scoped Ordinal
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Abstract numerical values are one dummy; functions are CPS values.
Nondeterministic iteration bounds are introduced only at actual Rec. -/
@[reducible] def valTy : SimpleTy → Aperture.InfinitaryTyped.Ty
  | .nat => .o
  | .arr A B => .arr (valTy A) (.arr (.arr (valTy B) .o) .o)
abbrev kTy (A : SimpleTy) : Aperture.InfinitaryTyped.Ty := .arr (valTy A) .o
abbrev cTy (A : SimpleTy) : Aperture.InfinitaryTyped.Ty := .arr (kTy A) .o

abbrev VT (Γ : List Aperture.InfinitaryTyped.Ty) (A : SimpleTy) := Aperture.InfinitaryTyped.Term Γ (valTy A)
abbrev CT (Γ : List Aperture.InfinitaryTyped.Ty) (A : SimpleTy) := Aperture.InfinitaryTyped.Term Γ (cTy A)
abbrev KT (Γ : List Aperture.InfinitaryTyped.Ty) (A : SimpleTy) := Aperture.InfinitaryTyped.Term Γ (kTy A)

def simpleVar {Γ : List SimpleTy} {i : Nat} {A : SimpleTy}
    (h : Γ[i]?=some A) : Aperture.InfinitaryTyped.Var (Γ.map valTy) (valTy A) := by
  induction Γ generalizing i with
  | nil => simp at h
  | cons a Γ ih =>
    cases i with
    | zero=>simp at h; subst A; exact .zero
    | succ i=>exact .succ (ih (by simpa using h))

def keepHead {Γ : List Aperture.InfinitaryTyped.Ty} {a k : Aperture.InfinitaryTyped.Ty} : Aperture.InfinitaryTyped.Ren (a::Γ) (a::k::Γ)
  | _,.zero=>.zero
  | _,.succ v=>.succ (.succ v)

def retT {Γ A} (v : VT Γ A) : CT Γ A :=
  .lam (.app (.var .zero) v.weaken)

def bindT {Γ A B} (f : CT Γ A) (h : CT (valTy A::Γ) B) : CT Γ B :=
  .lam (.app f.weaken (.lam (.app (h.rename keepHead) (.var (.succ .zero)))))

/-- Literal homogeneous iteration on the accumulator, with a dummy
numeric index. This term is finite for each n. -/
def iterT {Γ} {A : SimpleTy} (n : Nat)
    (f : VT Γ (.arr .nat (.arr A A))) (z : VT Γ A) (k : KT Γ A) : Aperture.InfinitaryTyped.Term Γ .o :=
  match n with
  | 0=>.app k z
  | n+1=>.app (.app f .leaf)
      (.lam (.app (.app (.var .zero) z.weaken)
        (.lam (iterT n f.weaken.weaken (.var .zero) k.weaken.weaken))))

/-- The fresh branch over n is administrative overapproximation;
a real source Rec chooses the one branch with its evaluated count. -/
def chooseT {Γ A} (f : Aperture.InfinitaryTyped.Var Γ (valTy (.arr .nat (.arr A A)))) (z : Aperture.InfinitaryTyped.Var Γ (valTy A)) : CT Γ A :=
  .lam (.node (fun n=>iterT n (.var (.succ f)) (.var (.succ z)) (.var .zero)))

def drawT {Γ} : CT Γ .nat := .lam (.node (fun _=>.app (.var .zero) .leaf))

def compile {Γ t A} (h : SimpleTyped Γ t A) : CT (Γ.map valTy) A :=
  match h with
  | .var h=>retT (.var (simpleVar h))
  | .num _=>retT .leaf
  | .draw=>drawT
  | .lam h=>retT (.lam (compile h))
  | .app f x=>bindT (compile f) (bindT (compile x).weaken
      (.app (.var (.succ .zero)) (.var .zero)))
  | .prim t u=>bindT (compile t) (bindT (compile u).weaken (retT .leaf))
  | .recur n z s=>bindT (compile n) (bindT (compile z).weaken
      (bindT (compile s).weaken.weaken (chooseT .zero (.succ .zero))))

open Aperture.Graded.ArrowFloor.Infinitary (RankLimit epsilonLimit omegaLimit)

/-- A simple CPS term can have any sufficiently large finite type
ceiling, provided its structural rank is below epsilon-zero. -/
theorem ceilingMono {Γ a B C} {t : Aperture.InfinitaryTyped.Term Γ a}
    (h : t.ceiling B) (hle : B≤C) : t.ceiling C := by
  induction t with
  | var => exact h.trans hle
  | leaf => trivial
  | lam t ih=>exact ⟨h.1.trans hle,ih h.2⟩
  | app f x ih jh=>exact ⟨ih h.1,jh h.2⟩
  | pair f x ih jh=>exact ⟨h.1.trans hle,ih h.2.1,jh h.2.2⟩
  | fst p ih | snd p ih=>exact ih h
  | node f ih=>exact fun n=>ih n (h n)

theorem goodMono {Γ a B C α} {t : Aperture.InfinitaryTyped.Term Γ a}
    (h : Aperture.Graded.ArrowFloor.Infinitary.Good B α t) (hle : B≤C) :
    Aperture.Graded.ArrowFloor.Infinitary.Good C α t := ⟨ceilingMono h.1 hle,h.2⟩

theorem iterGood {Γ A B α} (L : RankLimit α) (n : Nat)
    {f : VT Γ (.arr .nat (.arr A A))} {z : VT Γ A} {k : KT Γ A}
    (hf : Aperture.Graded.ArrowFloor.Infinitary.Good B α f) (hz : Aperture.Graded.ArrowFloor.Infinitary.Good B α z) (hk : Aperture.Graded.ArrowFloor.Infinitary.Good B α k)
    (b₁ : (kTy (.arr A A)).level≤B) (b₂ : (kTy A).level≤B)
    (bv : (valTy A).level≤B) (bf : (valTy (.arr A A)).level≤B) :
    Aperture.Graded.ArrowFloor.Infinitary.Good B α (iterT n f z k) := by
  induction n generalizing Γ with
  | zero=>exact Aperture.Graded.ArrowFloor.Infinitary.Good.app L hk hz
  | succ n ih =>
    apply Aperture.Graded.ArrowFloor.Infinitary.Good.app L (Aperture.Graded.ArrowFloor.Infinitary.Good.app L hf (Aperture.Graded.ArrowFloor.Infinitary.Good.leaf L))
    apply Aperture.Graded.ArrowFloor.Infinitary.Good.lam L
    · apply Aperture.Graded.ArrowFloor.Infinitary.Good.app L (Aperture.Graded.ArrowFloor.Infinitary.Good.app L (Aperture.Graded.ArrowFloor.Infinitary.Good.var L .zero bf) hz.weaken)
      apply Aperture.Graded.ArrowFloor.Infinitary.Good.lam L
      · exact ih hf.weaken.weaken (Aperture.Graded.ArrowFloor.Infinitary.Good.var L .zero bv) hk.weaken.weaken
      · exact b₂
    · exact b₁

theorem chooseGood {Γ A B} (f : Aperture.InfinitaryTyped.Var Γ (valTy (.arr .nat (.arr A A)))) (z : Aperture.InfinitaryTyped.Var Γ (valTy A))
    (b₀ : (cTy A).level≤B) (b₁ : (kTy (.arr A A)).level≤B)
    (b₂ : (kTy A).level≤B) (bv : (valTy A).level≤B)
    (bf : (valTy (.arr A A)).level≤B) (bs : (valTy (.arr .nat (.arr A A))).level≤B) :
    Aperture.Graded.ArrowFloor.Infinitary.Good B ε₀ (chooseT f z) := by
  apply Aperture.Graded.ArrowFloor.Infinitary.Good.lam epsilonLimit
  · apply Aperture.Graded.ArrowFloor.Infinitary.Good.nodeOmega
    intro n
    exact iterGood omegaLimit n (Aperture.Graded.ArrowFloor.Infinitary.Good.var omegaLimit _ bs) (Aperture.Graded.ArrowFloor.Infinitary.Good.var omegaLimit _ bv)
      (Aperture.Graded.ArrowFloor.Infinitary.Good.var omegaLimit _ b₂) b₁ b₂ bv bf
  · exact b₀

/-- Existence of one uniform finite ceiling, not a proof-dependent
supremum over the infinitary branches. -/
def Fit {Γ a} (t : Aperture.InfinitaryTyped.Term Γ a) : Prop := ∃ B,Aperture.Graded.ArrowFloor.Infinitary.Good B ε₀ t

theorem Fit.var {Γ a} (v : Aperture.InfinitaryTyped.Var Γ a) : Fit (.var v) := ⟨a.level,Aperture.Graded.ArrowFloor.Infinitary.Good.var epsilonLimit _ le_rfl⟩
theorem Fit.leaf {Γ : List Aperture.InfinitaryTyped.Ty} : Fit (.leaf (Γ:=Γ)) := ⟨0,Aperture.Graded.ArrowFloor.Infinitary.Good.leaf epsilonLimit⟩
theorem Fit.rename {Γ Δ a} {t : Aperture.InfinitaryTyped.Term Γ a} (h : Fit t) (r : Aperture.InfinitaryTyped.Ren Γ Δ) : Fit (t.rename r) := by
  obtain ⟨B,h⟩:=h
  exact ⟨B,h.rename r⟩
theorem Fit.weaken {Γ a b} {t : Aperture.InfinitaryTyped.Term Γ a} (h : Fit t) : Fit (t.weaken (b:=b)) := h.rename _
theorem Fit.lam {Γ a b} {t : Aperture.InfinitaryTyped.Term (a::Γ) b} (h : Fit t) : Fit (.lam t) := by
  obtain ⟨B,h⟩:=h
  exact ⟨max B (Aperture.InfinitaryTyped.Ty.arr a b).level,Aperture.Graded.ArrowFloor.Infinitary.Good.lam epsilonLimit (goodMono h (le_max_left _ _)) (le_max_right _ _)⟩
theorem Fit.app {Γ a b} {f : Aperture.InfinitaryTyped.Term Γ (.arr a b)} {x : Aperture.InfinitaryTyped.Term Γ a} (hf : Fit f) (hx : Fit x) : Fit (.app f x) := by
  obtain ⟨B,hf⟩:=hf
  obtain ⟨C,hx⟩:=hx
  exact ⟨max B C,Aperture.Graded.ArrowFloor.Infinitary.Good.app epsilonLimit (goodMono hf (le_max_left _ _)) (goodMono hx (le_max_right _ _))⟩

theorem retFit {Γ A} {v : VT Γ A} (h : Fit v) : Fit (retT v) :=
  Fit.lam (Fit.app (Fit.var .zero) h.weaken)
theorem bindFit {Γ A B} {f : CT Γ A} {h : CT (valTy A::Γ) B} (hf : Fit f) (hh : Fit h) : Fit (bindT f h) :=
  Fit.lam (Fit.app hf.weaken (Fit.lam (Fit.app (hh.rename keepHead) (Fit.var (.succ .zero)))))
theorem chooseFit {Γ A} (f : Aperture.InfinitaryTyped.Var Γ (valTy (.arr .nat (.arr A A)))) (z : Aperture.InfinitaryTyped.Var Γ (valTy A)) : Fit (chooseT f z) := by
  refine ⟨(cTy A).level+(kTy (.arr A A)).level+(kTy A).level+(valTy A).level+
    (valTy (.arr A A)).level+(valTy (.arr .nat (.arr A A))).level, chooseGood f z ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> omega

theorem drawFit {Γ} : Fit (drawT (Γ:=Γ)) := by
  apply Fit.lam
  refine ⟨(kTy .nat).level,Aperture.Graded.ArrowFloor.Infinitary.Good.nodeOmega (fun _=>Aperture.Graded.ArrowFloor.Infinitary.Good.app omegaLimit (Aperture.Graded.ArrowFloor.Infinitary.Good.var omegaLimit _ le_rfl) (Aperture.Graded.ArrowFloor.Infinitary.Good.leaf omegaLimit))⟩

theorem compileFit {Γ t A} (h : SimpleTyped Γ t A) : Fit (compile h) := by
  induction h with
  | var => exact retFit (Fit.var _)
  | num => exact retFit Fit.leaf
  | draw => exact drawFit
  | lam _ ih=>exact retFit (Fit.lam ih)
  | app _ _ ih jh=>exact bindFit ih (bindFit jh.weaken (Fit.app (Fit.var _) (Fit.var _)))
  | prim _ _ ih jh=>exact bindFit ih (bindFit jh.weaken (retFit Fit.leaf))
  | recur _ _ _ ihn ihz ihs=>exact bindFit ihn (bindFit ihz.weaken (bindFit ihs.weaken.weaken (chooseFit _ _)))

def emptyEnv : Aperture.InfinitaryTyped.Env [] := fun v=>nomatch v

def rootT {t} (h : SimpleTyped [] t .nat) : Aperture.InfinitaryTyped.Term [] .o :=
  .app (compile h) (.lam .leaf)

theorem rootBound {t} (h : SimpleTyped [] t .nat) :
    NativeQuery.TreeOrdinalInterpretation.rank ((rootT h).eval emptyEnv)<ε₀ := by
  obtain ⟨B,hb⟩:=Fit.app (compileFit h) (Fit.lam Fit.leaf)
  exact (rootT h).groundBound B hb.1 hb.2 emptyEnv

#print axioms compileFit
#print axioms rootBound
end ParameterFreeReaders.ZeroReader
