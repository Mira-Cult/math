import NativeChronologicalOracle
import OrderGradedReduction
set_option autoImplicit false
namespace NativeQuery.NativeProofReaderGrade
open NativeLongAsk NativeQuery.NativeChronologicalOracle NativeQuery.AddressedTypeTranslation
open NativeLongAsk.FinitePlan.Numeric NativeLongAsk.OrderPotential NativeLongAsk.OrderGradedTyping
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics

/-- The raw numerical context agrees with its list of admitted kinds.
An out-of-scope index cannot carry a legal raw kind. -/
def RawCtxMatches (g : Nat) (ctx : Nat→Nat) (Δ : List Kind) : Prop :=
  ∀ i n,ctx i=n→n≤g→Δ[i]?=some (levelKind n)

theorem RawCtxMatches.cons {g : Nat} {ctx : Nat→Nat} {Δ : List Kind}
    (h : RawCtxMatches g ctx Δ) (n : Nat) :
    RawCtxMatches g (setExtend n ctx) (levelKind n::Δ) := by
  intro i j hi hj
  cases i with
  | zero=>change n=j at hi;subst j;rfl
  | succ i=>exact h i j hi hj

theorem rawBound {g n : Nat} (h : (kindSort n).level<g+2) : n≤g := by
  rw [kindSortLevel] at h;omega

theorem rawLongGraded {g : Nat} {ctx : Nat→Nat} {a : Ty} {n : Nat}
    (h : RawLongTy (g+2) ctx a n) {Δ : List Kind} (he : RawCtxMatches g ctx Δ) :
    Graded g Δ a (levelKind n) := by
  induction h generalizing Δ with
  | var h hb=>exact .var (he _ _ h (rawBound hb)) ⟨_,rawBound hb,rfl⟩
  | arr h k ih ik=>exact .arr (ih he) (ik he)
  | all h hb ih=>exact .all ⟨_,rawBound h,rfl⟩ (ih (he.cons _))
  | lam h hb ih=>exact .lam ⟨_,rawBound h,rfl⟩ (ih (he.cons _))
  | app h hf ha iff ia=>exact .app (iff he) (ia he)

theorem rawFwdConversion {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : RawTyFwd a b) (ha : Graded g Δ a k) (hc : ContextOK g Δ) :
    Conversion g Δ k a b := by
  induction h with
  | refl=>exact .refl ha
  | step h f ih=>
    have hb := gradedStep h ha hc
    exact .trans (.edge h ha hb) (ih hb)

def ΓGraded (g : Nat) (Δ : List Kind) (Γ : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty),Γ[i]?=some a→Graded g Δ a .star

theorem ΓGraded.cons {g : Nat} {Δ : List Kind} {Γ : List Ty}
    (h : ΓGraded g Δ Γ) {a : Ty} (ha : Graded g Δ a .star) :
    ΓGraded g Δ (a::Γ) := by
  intro i b hb
  cases i with
  | zero=>simp at hb;subst b;exact ha
  | succ i=>exact h i b hb

theorem ΓGraded.weak {g : Nat} {Δ : List Kind} {Γ : List Ty}
    (h : ΓGraded g Δ Γ) (k : Kind) :
    ΓGraded g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) := by
  intro i a ha
  rw [List.getElem?_map] at ha
  cases e:Γ[i]? with
  | none=>simp [e] at ha
  | some b=>simp [e] at ha; subst a;exact (h _ _ e).weak _

/-- Reverse to grade-explicit typing, on exactly the scoped original
raw source. Forward raw conversions are preserved at their actual
graded endpoints. No unrestricted ungraded conversion is introduced. -/
theorem rawTypedGraded {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd (g+2) ctx Γ t a) {Δ : List Kind}
    (he : RawCtxMatches g ctx Δ) (hc : ContextOK g Δ) (hΓ : ΓGraded g Δ Γ) :
    GTyped g Δ Γ t a := by
  induction h generalizing Δ with
  | var e=>exact .var e (hΓ _ _ e)
  | lam ha hb ih =>
    have hA:=rawLongGraded ha he
    exact .lam hA (ih he hc (hΓ.cons hA))
  | app hf hx iff ia=>exact .app (iff he hc hΓ) (ia he hc hΓ)
  | @gen ctx Γ n b m hk hb ih =>
    have hK : AllowedKind g (levelKind n) := ⟨_,rawBound hk,rfl⟩
    exact .gen hK (ih (he.cons n) (hc.cons hK) (hΓ.weak _))
  | spec hf ha ih=>exact .spec (ih he hc hΓ) (rawLongGraded ha he)
  | ask hf ih=>exact .ask (ih he hc hΓ)
  | conv hm hv ih =>
    have hm' := ih he hc hΓ
    exact .conv hm' (rawFwdConversion hv (hm'.result hc) hc)

theorem proofReaderG {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    GTyped (n-2) [] [] (proofReader i).term CN := by
  apply rawTypedGraded (readerTyped i)
  · intro j k he hk
    simp [context] at he
    omega
  · intro i k h;simp at h
  · intro i a h;simp at h

#print axioms rawTypedGraded
#print axioms proofReaderG
end NativeQuery.NativeProofReaderGrade