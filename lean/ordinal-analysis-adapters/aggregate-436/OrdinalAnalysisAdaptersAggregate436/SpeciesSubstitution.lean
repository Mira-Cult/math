import OrdinalAnalysisAdaptersAggregate436.Species
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential

def SemanticRen (e e' : List AnySpecies) (r : Nat → Nat) : Prop :=
  ∀ (i : Nat) (S : AnySpecies), e[i]?=some S → e'[r i]?=some S

theorem SemanticRen.cons {e e' : List AnySpecies} {r : Nat→Nat}
    (h : SemanticRen e e' r) (S : AnySpecies) : SemanticRen (S::e) (S::e') (upRen r) := by
  intro i x hx
  cases i with
  | zero => exact hx
  | succ i => exact h i x hx

theorem Denote.ren {e e' : List AnySpecies} {r : Nat→Nat} {t : Ty} {S : AnySpecies}
    (h : Denote e t S) (hr : SemanticRen e e' r) : Denote e' (t.ren r) S := by
  induction h generalizing e' r with
  | var h => exact .var (hr _ _ h)
  | arr _ _ ia ib => exact .arr (ia hr) (ib hr)
  | all _ ih => exact .all (fun X=>ih X (hr.cons ⟨_,X⟩))
  | lam _ ih => exact .lam (fun X=>ih X (hr.cons ⟨_,X⟩))
  | app _ _ iff ia => exact .app (iff hr) (ia hr)

theorem Denote.weak {e : List AnySpecies} {t : Ty} {S : AnySpecies}
    (h : Denote e t S) (X : AnySpecies) : Denote (X::e) (t.ren (·+1)) S :=
  h.ren (fun _ _ h=>h)

def SemanticSub (e e' : List AnySpecies) (s : Nat → Ty) : Prop :=
  ∀ (i : Nat) (S : AnySpecies), e[i]?=some S → Denote e' (s i) S

theorem SemanticSub.cons {e e' : List AnySpecies} {s : Nat→Ty}
    (h : SemanticSub e e' s) (X : AnySpecies) :
    SemanticSub (X::e) (X::e') (Ty.upSub s) := by
  intro i S hs
  cases i with
  | zero => exact .var hs
  | succ i => exact (h i S hs).weak X

theorem Denote.sub {e e' : List AnySpecies} {s : Nat→Ty} {t : Ty} {S : AnySpecies}
    (h : Denote e t S) (hs : SemanticSub e e' s) : Denote e' (t.sub s) S := by
  induction h generalizing e' s with
  | var h => exact hs _ _ h
  | arr _ _ ia ib => exact .arr (ia hs) (ib hs)
  | all _ ih => exact .all (fun X=>ih X (hs.cons ⟨_,X⟩))
  | lam _ ih => exact .lam (fun X=>ih X (hs.cons ⟨_,X⟩))
  | app _ _ iff ia => exact .app (iff hs) (ia hs)

theorem Denote.plug {e : List AnySpecies} {a t : Ty} {X S : AnySpecies}
    (h : Denote (X::e) t S) (ha : Denote e a X) : Denote e (t.plug a) S := by
  apply h.sub
  intro i Y hy
  cases i with
  | zero =>
    simp at hy
    subst Y
    exact ha
  | succ i => exact .var hy

theorem Denote.step {t u : Ty} (h : TyStep t u) {e : List AnySpecies} {S : AnySpecies}
    (ht : Denote e t S) : Denote e u S := by
  induction h generalizing e S with
  | beta k b a =>
    cases ht with
    | app hf ha =>
      cases hf with
      | lam hb => exact (hb _).plug ha
  | arrL h ih =>
    cases ht with | arr ha hb => exact .arr (ih ha) hb
  | arrR h ih =>
    cases ht with | arr ha hb => exact .arr ha (ih hb)
  | all h ih =>
    cases ht with | all hb => exact .all (fun X=>ih (hb X))
  | lam h ih =>
    cases ht with | lam hb => exact .lam (fun X=>ih (hb X))
  | appL h ih =>
    cases ht with | app hf ha => exact .app (ih hf) ha
  | appR h ih =>
    cases ht with | app hf ha => exact .app hf (ih ha)

/-- The formation grammar's conversion rule uses one local beta
edge, possibly reversed, and checks both endpoint signatures. -/
theorem Denote.stepBack {t u : Ty} (h : TyStep t u) {e : List AnySpecies} {k : Kind} {S : SpeciesAt k}
    (ht : Kinded (kindEnv e) t k) (hu : Denote e u ⟨k,S⟩) : Denote e t ⟨k,S⟩ := by
  obtain ⟨T,hT⟩ := Denote.total ht (e:=e) rfl
  have eq := Denote.unique (hT.step h) hu
  exact eq ▸ hT

#print axioms Denote.ren
#print axioms Denote.plug
#print axioms Denote.step
#print axioms Denote.stepBack
end NativeLongAsk.OrderSemantic