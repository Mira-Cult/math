import GradedClocks.Internal.ApertureOpenModel

/-! Agreement on precisely the formula constructors used by the
canonical represented edge and the closed WO target. -/
namespace Aperture.Bridge.OpenLK.Model
open Pure.Oracle Descent
open Aperture.Pure (extend bump)
open Syntax (Proper)
open Arith (N)
open Counter (Comp Arr)
open Positive (fn jt andT exT stT gdT realT X0 PRel Real Reals J Atom Both All Ex St Gd Every)
open Aperture.Bridge.Stable (Family Cl clTy)
open Z3Source


inductive Shared : Fm → Prop where
  | bot : Shared .bot
  | eq {x y} : Shared (.eqN x y)
  | mem {x i} : Shared (.memN x i)
  | neg {a} : Shared a → Shared (.neg a)
  | imp {a b} : Shared a → Shared b → Shared (.imp a b)
  | and {a b} : Shared a → Shared b → Shared (.and a b)
  | num {a} : Shared a → Shared (.all .nat a)
  | ex {a} : Shared a → Shared (.ex .nat a)
  | real {a} : Shared a → Shared (.all .real a)

namespace Shared
variable {a : Fm}

theorem type (h : Shared a) : ty a = Positive.ty a := by
  induction h <;> simp_all [ty,Positive.ty,Fm.eqN,Fm.memN] <;> rfl

theorem meaning (h : Shared a) (g R v) :
    sem g R a v = Positive.sem g R v.nums v.reals a := by
  induction h generalizing v with
  | bot | eq | mem => rfl
  | neg _ ih => rw [sem,Positive.sem,ih]
  | imp _ _ ih jh | and _ _ ih jh => rw [sem,Positive.sem,ih,jh]
  | num _ ih =>
    apply congrArg (All g)
    funext i; exact ih (v.num i)
  | ex _ ih =>
    apply congrArg (Ex g R)
    funext i; exact ih (v.num i)
  | real _ ih =>
    apply congrArg (Every g R)
    funext X; exact ih (v.real X)

theorem bundle {m} {f : Fin m → Fm} (h : ∀ i, Shared (f i)) :
    Shared (Formula.conjunction m f) := by
  induction m with
  | zero => exact .neg .bot
  | succ m ih => exact .and (h 0) (ih (fun i => h i.succ))

theorem pack (m) (h : Shared a) : Shared (Formula.exVec m a) := by
  induction m generalizing a with
  | zero => exact h
  | succ m ih => exact ih (.ex h)

theorem represented {n} (p : PR n) (xs : Formula.Terms n) (y : NumTm) :
    Shared (Formula.represent p xs y) := by
  induction p generalizing y with
  | zero | succ | proj => exact .eq
  | @comp _ m f gs ih hs =>
    rw [Formula.represent]
    exact pack m (.and (bundle (fun i => hs i _ _)) (ih _ _))
  | recN b f hb hf =>
    rw [Formula.represent]
    exact .real (.imp (.and (.num (.imp (hb _ _) .mem))
      (.num (.num (.num (.imp (.and .mem (hf _ _)) .mem))))) .mem)

theorem target (p : PR 2) : Shared (Analysis.sentence p) :=
  .real (.imp (.and (.num (.ex .mem))
    (.num (.num (.num (.imp (.and .mem .mem) .eq)))))
    (.ex (.ex (.ex (.and .mem (.and .mem (.neg (represented p _ _))))))))

end Shared

def origin : Assignment := ⟨fun _ => 0,fun _ _ _ => False,fun _ _ _ => False⟩

theorem matching (p : PR 2) : Matches (lang Ctx.z3) p where
  empty := rfl
  type := (viewTy _ _).trans (Shared.target p).type
  sound g R ρ := by
    refine ⟨origin,?_,(viewSem _ _ _ _ _).trans ((Shared.target p).meaning g R origin)⟩
    exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

def witness (i : Input Formula.formula) (r : Needs lang Ctx.z3 i.proof) : Analysis.Witness i.code :=
  realizeInput i (matching i.code) r

def compileStages (back : Backend) (f : Kit lang 3) : Stages Formula.formula :=
  stages back f matching

end Aperture.Bridge.OpenLK.Model
