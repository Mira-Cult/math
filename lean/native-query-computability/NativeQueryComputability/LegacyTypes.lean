import NativeQueryComputability.LegacyArithmetic

/-! Literal coding of the old positive PR relation realizer types. -/
namespace NativeQuery.LegacyImageTypes
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates
open NativeQuery.AddressedTypeCoding
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation)
open Aperture.Bridge (PR)
open Aperture.Bridge.Positive (imageTy bundleT packedT)
open Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2048
local instance : Inhabited Ty := ⟨Ty.ground⟩

abbrev jt (a : Ty) := fn (fn a G) G
abbrev andTy (a b : Ty) := fn (fn a (fn b G)) G
abbrev exTy (a : Ty) := fn (fn G (fn a G)) G
abbrev x0 := Ty.var 0
abbrev stTy (a : Ty) := fn G (fn (jt a) a)
abbrev gdTy (a : Ty) := fn G (fn G (fn (jt G) (andTy (fn a a) (fn a a))))
abbrev realTy (a : Ty) := Ty.all 0 (fn (stTy x0) (fn (gdTy x0) a))
abbrev baseTy (b : Ty) := fn G (fn b x0)
abbrev stepTy (s : Ty) := fn G (fn G (fn G (fn (andTy x0 s) x0)))
abbrev recursionTy (b s : Ty) := realTy (fn (andTy (baseTy b) (stepTy s)) x0)

def bundle : List Ty→Ty
  | []=>fn G G
  | a::as=>andTy a (bundle as)
def packed (m : Nat) (a : Ty) : Ty := Nat.rec a (fun _ b=>exTy b) m

theorem bundleExact (ps : Fin m→PR n) :
    bundle (List.ofFn fun i=>annotation (imageTy (ps i))) = annotation (bundleT m fun i=>imageTy (ps i)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.ofFn_succ,bundle,ih];rfl
theorem packedSwap (m : Nat) (t : Ty) : packed m (exTy t)=exTy (packed m t) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change exTy (packed m (exTy t))=exTy (exTy (packed m t))
    rw [ih]
theorem packedExact (m : Nat) (a : Aperture.Syntax.Proper) :
    packed m (annotation a)=annotation (packedT m a) := by
  induction m generalizing a with
  | zero=>rfl
  | succ m ih=>
    change exTy (packed m (annotation a))=annotation (packedT m (Aperture.Bridge.Positive.exT a))
    rw [←packedSwap,←ih];rfl

def imageOps : FoldOps Ty where
  zero := jt G
  succ := jt G
  proj _ := jt G
  comp m f args := packed m (andTy (bundle args) f)
  recN b s := recursionTy b s

theorem imageOpsExact (p : PR n) : imageOps.direct p=annotation (imageTy p) := by
  induction p with
  | zero|succ|proj=>rfl
  | @comp n m f gs hf hg=>
    change packed m (andTy (bundle (List.ofFn fun i=>imageOps.direct (gs i))) (imageOps.direct f))=_
    simp only [hf,hg,bundleExact]
    change packed m (annotation (Aperture.Bridge.Positive.andT
      (bundleT m fun i=>imageTy (gs i)) (imageTy f)))=_
    rw [packedExact];rfl
  | recN b s hb hs=>
    change recursionTy (imageOps.direct b) (imageOps.direct s)=_
    rw [hb,hs];rfl

variable {X : Type} [Primcodable X]
theorem fnPrim {a b : X→Ty} (ha : Primrec a) (hb : Primrec b) : Primrec (fun x=>fn (a x) (b x)) := arrPrim.comp ha hb
theorem andTyPrim {a b : X→Ty} (ha : Primrec a) (hb : Primrec b) : Primrec (fun x=>andTy (a x) (b x)) :=
  fnPrim (fnPrim ha (fnPrim hb (Primrec.const G))) (Primrec.const G)
theorem exTyPrim : Primrec exTy :=
  fnPrim (fnPrim (Primrec.const G) (fnPrim Primrec.id (Primrec.const G))) (Primrec.const G)
theorem bundlePrim : Primrec bundle := by
  have h : Primrec (fun p : Ty×Ty=>andTy p.2 p.1) := andTyPrim Primrec.snd Primrec.fst
  have e : ∀ l : List Ty, l.foldr andTy (fn G G)=bundle l := by
    intro l; induction l with |nil=>rfl |cons a as ih=>simp [bundle,ih]
  exact (Primrec.list_foldr Primrec.id (Primrec.const (fn G G))
    ((andTyPrim (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq e

theorem packedPrim : Primrec₂ packed := by
  exact Primrec₂.mk (Primrec.nat_rec' Primrec.fst Primrec.snd ((exTyPrim.comp Primrec.snd).comp Primrec.snd).to₂)

theorem imageCompPrim : Primrec (fun p : Nat×Ty×List Ty=>imageOps.comp p.1 p.2.1 p.2.2) :=
  packedPrim.comp Primrec.fst
    (andTyPrim (bundlePrim.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
theorem imageRecPrim : Primrec₂ imageOps.recN := by
  let Y := Ty×Ty
  have hb : Primrec (fun p : Y=>baseTy p.1) := fnPrim (Primrec.const G) (fnPrim Primrec.fst (Primrec.const x0))
  have hs : Primrec (fun p : Y=>stepTy p.2) := fnPrim (Primrec.const G)
    (fnPrim (Primrec.const G) (fnPrim (Primrec.const G) (fnPrim (andTyPrim (Primrec.const x0) Primrec.snd) (Primrec.const x0))))
  exact Primrec₂.mk (allPrim.comp (Primrec.const 0) (fnPrim (Primrec.const (stTy x0))
    (fnPrim (Primrec.const (gdTy x0)) (fnPrim (andTyPrim hb hs) (Primrec.const x0)))))

def imageNumeric (p : Nat) := imageOps.fold p
theorem imageNumericPrim : Primrec imageNumeric := imageOps.foldPrim (Primrec.const _) imageCompPrim imageRecPrim
theorem imageNumericExact (p : PR n) : imageNumeric (serial p)=annotation (imageTy p) :=
  (imageOps.fold_serial p).trans (imageOpsExact p)

#print axioms imageNumericPrim
#print axioms imageNumericExact
end NativeQuery.LegacyImageTypes

/-! Context transports do not alter the local raw constructor events.
Type transports for old generalization and specialization preserve the
actual output annotation and original specialization operand. -/
namespace NativeQuery.LegacyEventCasts
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation level)
open Aperture.Tier.Native.Ask (Check legacy)
open Aperture.Pure.Oracle (E IsValue)
open Aperture.Syntax (Proper Argument normalize)
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates

theorem ctxCast {g : Nat} {Γ Δ : List Ty} {m : E} {a : Ty} (h : Γ=Δ) (d : Check g Γ m a) :
    events (cast (congrArg (fun c=>Check g c m a) h) d)=events d := by cases h;rfl
theorem tyCast {g : Nat} {Γ : List Ty} {m : E} {a b : Ty} (h : a=b) (d : Check g Γ m a) :
    events (cast (congrArg (Check g Γ m) h) d)=events d := by cases h;rfl
theorem oldTyCast {g : Nat} {Γ : List Proper} {m : E} {a b : Proper} (h : a=b)
    (d : Aperture.Pure.Oracle.Check Γ m a) (one : 1≤g) :
    events (legacy one (cast (congrArg (Aperture.Pure.Oracle.Check Γ m) h) d))=events (legacy one d) := by cases h;rfl

theorem ctxMpr {g : Nat} {Γ Δ : List Ty} {m : E} {a : Ty}
    (h : Check g Δ m a=Check g Γ m a) (e : Γ=Δ) (d : Check g Γ m a) :
    events (h.mpr d)=events d := by cases e;rfl
theorem tyMpr {g : Nat} {Γ : List Ty} {m : E} {a b : Ty}
    (h : Check g Γ m b=Check g Γ m a) (e : a=b) (d : Check g Γ m a) :
    events (h.mpr d)=events d := by cases e;rfl

theorem genExact {g : Nat} (one : 1≤g) {Γ : List Proper} {op : Bool} {m : E} {a : Proper}
    (v : IsValue m) (d : Aperture.Pure.Oracle.Check (Γ.map (Aperture.Pure.bump op)) m a) :
    events (legacy one (.gen v d))=genE (level op) (annotation a) (events (legacy one d)) := by
  conv_lhs => rw [legacy]
  simp only [events]
  rw [ctxMpr _ (Aperture.Tier.F3.context Γ op) (legacy one d)]
  rfl

theorem specExact {g : Nat} (one : 1≤g) {Γ : List Proper} {m : E} {a : Proper}
    (x : Argument) (v : IsValue m) (d : Aperture.Pure.Oracle.Check Γ m (.all x.operator a)) :
    events (legacy one (.spec x v d))=specE (level x.operator) (annotation x.body)
      (annotation (normalize x a)) (events (legacy one d)) := by
  conv_lhs => rw [legacy]
  erw [tyMpr _ (Aperture.Tier.F3.specialized x a)]
  simp only [events,specE]
  rw [Aperture.Tier.F3.specialized]
  rfl

#print axioms genExact
#print axioms specExact
end NativeQuery.LegacyEventCasts
