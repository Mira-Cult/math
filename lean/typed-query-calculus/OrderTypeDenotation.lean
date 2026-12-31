import NativeSubstitutionLaws
set_option autoImplicit false
namespace NativeLongAsk.TypeDenotation
open NativeLongAsk

/-- Generic finite-kind type algebra: arrows and universal
quantification are operations on a chosen proper-type carrier;
higher kinds are interpreted by mathematical functions. -/
def KindCarrier (P : Type) : Kind→Type
  | .star=>P
  | .arr k l=>KindCarrier P k→KindCarrier P l

structure TypeAlgebra where
  proper : Type
  dummy : proper
  arrow : proper→proper→proper
  universal : (k : Kind)→(KindCarrier proper k→proper)→proper

abbrev Any (L : TypeAlgebra) := (k : Kind) × KindCarrier L.proper k

/-- The denotation relation is defined entirely on the chosen type algebra;
no operational dictionary is involved in type abstraction/application. -/
inductive Denote (L : TypeAlgebra) : List (Any L) → Ty → Any L → Prop where
  | var {e : List (Any L)} {i : Nat} {x : Any L} :
      e[i]? = some x → Denote L e (.var i) x
  | arr {e : List (Any L)} {a b : Ty} {A B : L.proper} :
      Denote L e a ⟨.star,A⟩ → Denote L e b ⟨.star,B⟩ →
      Denote L e (.arr a b) ⟨.star,L.arrow A B⟩
  | all {e : List (Any L)} {k : Kind} {b : Ty} {F : KindCarrier L.proper k → L.proper} :
      (∀ X, Denote L (⟨k,X⟩::e) b ⟨.star,F X⟩) →
      Denote L e (.all k b) ⟨.star,L.universal k F⟩
  | lam {e : List (Any L)} {k l : Kind} {b : Ty} {F : KindCarrier L.proper k → KindCarrier L.proper l} :
      (∀ X, Denote L (⟨k,X⟩::e) b ⟨l,F X⟩) →
      Denote L e (.lam k b) ⟨.arr k l,F⟩
  | app {e : List (Any L)} {f a : Ty} {k l : Kind} {F : KindCarrier L.proper k → KindCarrier L.proper l}
      {S : KindCarrier L.proper k} :
      Denote L e f ⟨.arr k l,F⟩ → Denote L e a ⟨k,S⟩ →
      Denote L e (.app f a) ⟨l,F S⟩

variable {L : TypeAlgebra}

def kindEnv (e : List (Any L)) : List Kind := e.map Sigma.fst

def dummy (L : TypeAlgebra) : (k : Kind) → KindCarrier L.proper k
  | .star => L.dummy
  | .arr _ l => fun _ => dummy L l

theorem Denote.kinded {e : List (Any L)} {t : Ty} {S : Any L}
    (h : Denote L e t S) : Kinded (kindEnv e) t S.1 := by
  induction h with
  | var h => exact .var (by simp [kindEnv,h])
  | arr _ _ ia ib => exact .arr ia ib
  | all h ih => exact .all (ih (dummy L _))
  | lam h ih => exact .lam (ih (dummy L _))
  | app _ _ iff ia => exact .app iff ia

theorem Denote.unique {e : List (Any L)} {t : Ty} {S T : Any L}
    (h : Denote L e t S) (h' : Denote L e t T) : S=T := by
  induction h generalizing T with
  | var h =>
    cases h' with
    | var h' => exact Option.some.inj (h.symm.trans h')
  | arr _ _ ia ib =>
    cases h' with
    | arr ha hb =>
      have ea := ia ha
      have eb := ib hb
      cases ea
      cases eb
      rfl
  | all _ ih =>
    cases h' with
    | all h' =>
      have eq := funext (fun x => by
        have e := ih x (h' x)
        exact eq_of_heq (Sigma.mk.inj e).2)
      cases eq
      rfl
  | lam _ ih =>
    cases h' with
    | lam h' =>
      have ek := congrArg Sigma.fst (ih (dummy L _) (h' (dummy L _)))
      cases ek
      have eq := funext (fun x => by
        have e := ih x (h' x)
        exact eq_of_heq (Sigma.mk.inj e).2)
      cases eq
      rfl
  | app _ _ iff ia =>
    cases h' with
    | app hf ha =>
      have ef := iff hf
      have ea := ia ha
      cases ef
      cases ea
      rfl

theorem kindEnvCons (e : List (Any L)) (k : Kind) (S : KindCarrier L.proper k) :
    kindEnv (⟨k,S⟩::e) = k::kindEnv e := rfl

theorem lookupCarrier {e : List (Any L)} {i : Nat} {k : Kind}
    (h : (kindEnv e)[i]?=some k) : ∃ S : KindCarrier L.proper k, e[i]?=some ⟨k,S⟩ := by
  cases he : e[i]? with
  | none => simp [kindEnv,he] at h
  | some x =>
    have ek : x.1=k := by simpa [kindEnv,he] using h
    cases x with
    | mk l S =>
      simp at ek
      subst l
      exact ⟨S,rfl⟩

theorem Denote.total {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Kinded Δ t k) {e : List (Any L)} (he : kindEnv e=Δ) :
    ∃ S : KindCarrier L.proper k, Denote L e t ⟨k,S⟩ := by
  induction h generalizing e with
  | var h =>
    obtain ⟨S,hs⟩ := lookupCarrier (he.symm ▸ h)
    exact ⟨S,.var hs⟩
  | arr _ _ ia ib =>
    obtain ⟨A,ha⟩ := ia he
    obtain ⟨B,hb⟩ := ib he
    exact ⟨_,.arr ha hb⟩
  | all h ih =>
    rename_i Δ k b
    have hB := fun X : KindCarrier L.proper k => ih (e:=⟨k,X⟩::e) (by rw [kindEnvCons,he])
    exact ⟨_,.all (fun X=>Classical.choose_spec (hB X))⟩
  | lam h ih =>
    rename_i Δ k b l
    have hB := fun X : KindCarrier L.proper k => ih (e:=⟨k,X⟩::e) (by rw [kindEnvCons,he])
    exact ⟨_,.lam (fun X=>Classical.choose_spec (hB X))⟩
  | app _ _ iff ia =>
    obtain ⟨F,hf⟩ := iff he
    obtain ⟨S,hs⟩ := ia he
    exact ⟨_,.app hf hs⟩

def SemanticRen (e e' : List (Any L)) (r : Nat → Nat) : Prop :=
  ∀ (i : Nat) (S : Any L), e[i]?=some S → e'[r i]?=some S

theorem SemanticRen.cons {e e' : List (Any L)} {r : Nat→Nat}
    (h : SemanticRen e e' r) (S : Any L) : SemanticRen (S::e) (S::e') (upRen r) := by
  intro i x hx
  cases i with
  | zero => exact hx
  | succ i => exact h i x hx

theorem Denote.ren {e e' : List (Any L)} {r : Nat→Nat} {t : Ty} {S : Any L}
    (h : Denote L e t S) (hr : SemanticRen e e' r) : Denote L e' (t.ren r) S := by
  induction h generalizing e' r with
  | var h => exact .var (hr _ _ h)
  | arr _ _ ia ib => exact .arr (ia hr) (ib hr)
  | all _ ih => exact .all (fun X=>ih X (hr.cons ⟨_,X⟩))
  | lam _ ih => exact .lam (fun X=>ih X (hr.cons ⟨_,X⟩))
  | app _ _ iff ia => exact .app (iff hr) (ia hr)

theorem Denote.weak {e : List (Any L)} {t : Ty} {S : Any L}
    (h : Denote L e t S) (X : Any L) : Denote L (X::e) (t.ren (·+1)) S :=
  h.ren (fun _ _ h=>h)

def SemanticSub (e e' : List (Any L)) (s : Nat → Ty) : Prop :=
  ∀ (i : Nat) (S : Any L), e[i]?=some S → Denote L e' (s i) S

theorem SemanticSub.cons {e e' : List (Any L)} {s : Nat→Ty}
    (h : SemanticSub e e' s) (X : Any L) :
    SemanticSub (X::e) (X::e') (Ty.upSub s) := by
  intro i S hs
  cases i with
  | zero => exact .var hs
  | succ i => exact (h i S hs).weak X

theorem Denote.sub {e e' : List (Any L)} {s : Nat→Ty} {t : Ty} {S : Any L}
    (h : Denote L e t S) (hs : SemanticSub e e' s) : Denote L e' (t.sub s) S := by
  induction h generalizing e' s with
  | var h => exact hs _ _ h
  | arr _ _ ia ib => exact .arr (ia hs) (ib hs)
  | all _ ih => exact .all (fun X=>ih X (hs.cons ⟨_,X⟩))
  | lam _ ih => exact .lam (fun X=>ih X (hs.cons ⟨_,X⟩))
  | app _ _ iff ia => exact .app (iff hs) (ia hs)

theorem Denote.plug {e : List (Any L)} {a t : Ty} {X S : Any L}
    (h : Denote L (X::e) t S) (ha : Denote L e a X) : Denote L e (t.plug a) S := by
  apply h.sub
  intro i Y hy
  cases i with
  | zero =>
    simp at hy
    subst Y
    exact ha
  | succ i => exact .var hy

theorem Denote.step {t u : Ty} (h : TyStep t u) {e : List (Any L)} {S : Any L}
    (ht : Denote L e t S) : Denote L e u S := by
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
theorem Denote.stepBack {t u : Ty} (h : TyStep t u) {e : List (Any L)} {k : Kind} {S : KindCarrier L.proper k}
    (ht : Kinded (kindEnv e) t k) (hu : Denote L e u ⟨k,S⟩) : Denote L e t ⟨k,S⟩ := by
  obtain ⟨T,hT⟩ := Denote.total ht (e:=e) rfl
  have eq := Denote.unique (hT.step h) hu
  exact eq ▸ hT




#print axioms Denote.total
#print axioms Denote.unique
#print axioms Denote.stepBack
end NativeLongAsk.TypeDenotation