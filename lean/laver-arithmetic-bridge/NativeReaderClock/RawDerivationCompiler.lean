import NativeReaderClock.NormalizerLaws
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeQuery.NativeReaderClock
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term levelKind CN)
open NativeQuery.NativeAnnotationErasure
open Aperture.Tier Aperture.Tier.Native

/-- Finite derivation data for exactly the published RawTypedFwd rules.
Only the typing/kinding evidence is erased; the actual rule tree is
retained so compilation computes a width, not merely its existence. -/
inductive RawDerivation (k : Nat) : (Nat→Nat) → List RTy → Term → RTy → Type where
  | var {ctx Γ i a} : Γ[i]?=some a → RawDerivation k ctx Γ (.var i) a
  | lam {ctx Γ a b m} : RawLongTy k ctx a 0 → RawDerivation k ctx (a::Γ) m b →
      RawDerivation k ctx Γ (.lam a m) (.arr a b)
  | app {ctx Γ f x a b} : RawDerivation k ctx Γ f (.arr a b) → RawDerivation k ctx Γ x a →
      RawDerivation k ctx Γ (.app f x) b
  | gen {ctx Γ j b m} : (kindSort j).level<k →
      RawDerivation k (setExtend j ctx) (Γ.map (fun a=>a.ren (·+1))) m b →
      RawDerivation k ctx Γ (.gen (levelKind j) m) (.all (levelKind j) b)
  | spec {ctx Γ f j b a} : RawDerivation k ctx Γ f (.all (levelKind j) b) → RawLongTy k ctx a j →
      RawDerivation k ctx Γ (.spec f a) (b.plug a)
  | ask {ctx Γ f a} : RawDerivation k ctx Γ f (.arr CN a) → RawDerivation k ctx Γ (.ask f) a
  | conv {ctx Γ m a b} : RawDerivation k ctx Γ m a → RawTyFwd a b → RawDerivation k ctx Γ m b

theorem RawDerivation.checked {k : Nat} {ctx : Nat→Nat} {Γ : List RTy} {t : Term} {a : RTy}
    (d : RawDerivation k ctx Γ t a) : RawTypedFwd k ctx Γ t a := by
  induction d with
  | var e=>exact .var e
  | lam ha _ ih=>exact .lam ha ih
  | app _ _ ih₁ ih₂=>exact .app ih₁ ih₂
  | gen hn _ ih=>exact .gen hn ih
  | spec _ ha ih=>exact .spec ih ha
  | ask _ ih=>exact .ask ih
  | conv _ e ih=>exact .conv ih e

theorem derivationExists {k : Nat} {ctx : Nat→Nat} {Γ : List RTy} {t : Term} {a : RTy}
    (h : RawTypedFwd k ctx Γ t a) : Nonempty (RawDerivation k ctx Γ t a) := by
  induction h with
  | var e=>exact ⟨.var e⟩
  | lam ha _ ih=>obtain ⟨d⟩:=ih;exact ⟨.lam ha d⟩
  | app _ _ ih₁ ih₂=>obtain ⟨f⟩:=ih₁;obtain ⟨x⟩:=ih₂;exact ⟨.app f x⟩
  | gen hn _ ih=>obtain ⟨d⟩:=ih;exact ⟨.gen hn d⟩
  | spec _ ha ih=>obtain ⟨d⟩:=ih;exact ⟨.spec d ha⟩
  | ask _ ih=>obtain ⟨d⟩:=ih;exact ⟨.ask d⟩
  | conv _ e ih=>obtain ⟨d⟩:=ih;exact ⟨.conv d e⟩

/-- Actual executable normalization of the finite original derivation
into the checked normalized addressed certificate. No proof search,
choice of a proof, or ordinal comparison occurs in this recursion. -/
def RawDerivation.normalize {g : Nat} {ctx : Nat→Nat} {Γ : List RTy} {t : Term} {a : RTy}
    (d : RawDerivation (g+2) ctx Γ t a) (hc : ∀ i,(kindSort (ctx i)).level<g+2)
    (hΓ : RawCtxWell (g+2) ctx Γ) :
    NormalizedCheck g (Γ.map (normalizeType ctx)) (shape t) (normalizeType ctx a) := by
  let H := normalizationLaws g
  match d with
  | .var e=>exact .var (by rw [List.getElem?_map,e];rfl)
  | .lam ha d=>exact .lam (d.normalize hc (rawCtxCons hΓ ha))
  | .app f x=>exact .app (f.normalize hc hΓ) (x.normalize hc hΓ)
  | @RawDerivation.gen _ ctx Γ j b m hj d=>
    have dn := d.normalize (extendedKindBound hc hj) (rawCtxWeak hΓ j)
    rw [normalizedCtxWeak H hΓ j] at dn
    have h : j≤g := by rw [kindSortLevel] at hj;omega
    rw [normalizeAll]
    exact .gen h dn
  | @RawDerivation.spec _ ctx Γ f j b a df ha=>
    have dn := df.normalize hc hΓ
    rw [normalizeAll] at dn
    have hj : j≤g := by have h:=rawKindBound (by omega) ha;rw [kindSortLevel] at h;omega
    have hb := (rawAllInv (rawTypedResult df.checked hc hΓ)).2
    rw [H.substitution _ _ _ _ hc hb ha]
    exact .spec _ hj dn
  | .ask d=>
    have dn:=d.normalize hc hΓ
    rw [normalizeType,normalizeCN] at dn
    exact .ask dn
  | .conv d e=>
    rw [←H.conversion _ _ _ hc (rawTypedResult d.checked hc hΓ) e]
    exact d.normalize hc hΓ

def RawDerivation.root {g : Nat} {t : Term} {a : RTy}
    (d : RawDerivation (g+2) (fun _=>0) [] t a) :
    NormalizedCheck g [] (shape t) (normalizeType (fun _=>0) a) :=
  d.normalize (by intro i;simp [kindSortLevel]) (by intro i a e;simp at e)

def RawDerivation.width {g : Nat} {t : Term} {a : RTy}
    (d : RawDerivation (g+2) (fun _=>0) [] t a) : Nat := d.root.width

#print axioms RawDerivation.normalize
#print axioms RawDerivation.width
end NativeQuery.NativeReaderClock
