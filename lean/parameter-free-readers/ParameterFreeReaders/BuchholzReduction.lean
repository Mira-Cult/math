import ParameterFreeReaders.BuchholzInversion

namespace ParameterFreeReaders.Buchholz

theorem rawConcatAssoc (a b c : Term) :
    rawConcat a (rawConcat b c)=rawConcat (rawConcat a b) c := by
  induction a with
  | zero => rfl
  | cons i u t iu it => simp [rawConcat,it]

theorem RestrictedPath.concatNonempty {t u : Term} (p : RestrictedPath t u) (a : Term)
    (hp : p.indices≠[]) : (p.concat a).indices≠[] := by
  cases p with
  | same => exact False.elim (hp rfl)
  | step => intro h; cases h

theorem deleteRestrictedNonempty {t : Term} (ht : t≠.zero) :
    (deleteRestricted t).indices≠[] := by
  rw [deleteRestricted]
  simp [ht,RestrictedPath.indices]

def RestrictedPath.castEnd {a b c : Term} (h : b=c) (p : RestrictedPath a b) :
    RestrictedPath a c := h ▸ p

theorem RestrictedPath.castEndIndices {a b c : Term} (h : b=c)
    (p : RestrictedPath a b) : (p.castEnd h).indices=p.indices := by
  subst c
  rfl

def leftDelete (a b : Term) : RestrictedPath (rawConcat a b) a :=
  ((deleteRestricted b).concat a).castEnd (rawConcatZero a)

theorem leftDeleteNonempty (a b : Term) (hb : b≠.zero) :
    (leftDelete a b).indices≠[] := by
  unfold leftDelete
  rw [RestrictedPath.castEndIndices]
  exact (deleteRestricted b).concatNonempty a (deleteRestrictedNonempty hb)

def twoChildren {H : Type} (x y : H) : Nat → Option H
  | 0 => some x
  | 1 => some y
  | _ => none

def orientedChildren {H : Type} (swap : Bool) (x y : H) : Nat → Option H :=
  if swap then twoChildren y x else twoChildren x y

def reductionHead {H : Type} (R : H → H → H) (J : Nat → H → H) (x : H)
    (principalAx : Bool) (selected : Option Nat) (invertIndex : Nat) (swap : Bool) : SourceHead H → SourceHead H
  | .axiom => if principalAx then .repetition x else .axiom
  | .repetition q => .repetition (R x q)
  | .ordinary p =>
    match selected.bind p with
    | some q => .ordinary (orientedChildren swap (J invertIndex x) (R x q))
    | none => .ordinary (fun n => (p n).map (R x))
  | .high μ s E p => .high μ (R x s) E (fun q => R x (p q))

/-- Source equations of the one-sided cut reduction R_C. The inversion
operation is supplied as a concrete majorizer transformer (for example
the checked J transform), not as an ordinal or termination assumption. -/
structure ReductionSource (H : Type) (head : H → SourceHead H) where
  R : H → H → H
  J : Nat → H → H
  principalAx : H → Bool
  selected : H → Option Nat
  invertIndex : H → Nat
  swap : H → Bool
  valid : H → H → Prop
  headEq : ∀ x y, valid x y →
    head (R x y)=reductionHead R J x (principalAx y) (selected y) (invertIndex y) (swap y) (head y)
  repValid : ∀ {x y q}, valid x y → head y=.repetition q → valid x q
  ordValid : ∀ {x y p n q}, valid x y → head y=.ordinary p → p n=some q → valid x q
  specialValid : ∀ {x y μ s E p}, valid x y → head y=.high μ s E p → valid x s
  genuineValid : ∀ {x y μ s E p q}, valid x y → head y=.high μ s E p → E q → valid x (p q)
  inversion : ∀ a x y p n q, valid x y → head y=.ordinary p →
    selected y=some n → p n=some q → Majorizer H head a x →
      Majorizer H head a (J (invertIndex y) x)

/-- R retains the first majorizer and recurses on actual proper subcalls
in its second input. Nonprincipal high inputs remain genuine and are
passed unchanged to the original callback. -/
def reductionMajorizer {H : Type} {head : H → SourceHead H} (C : ReductionSource H head)
    (a₀ : Term) (x : H) (left : Majorizer H head a₀ x) :
    (a₁ : Term) → (y : H) → C.valid x y → Majorizer H head a₁ y →
      Majorizer H head (rawConcat a₀ a₁) (C.R x y) :=
  rawCallsWellFounded.fix fun a₁ rec y hv w => by
    have hc := C.headEq x y hv
    cases E : majorizerView w with
    | «axiom» eq nz =>
      rw [eq] at hc
      cases hp : C.principalAx y with
      | false =>
        simp [reductionHead,hp] at hc
        exact majorizerBuild (.axiom _ hc (rawConcatNonzero nz))
      | true =>
        simp [reductionHead,hp] at hc
        exact majorizerBuild (.repetition _ _ hc a₀ (leftDelete a₀ a₁)
          (leftDeleteNonempty a₀ a₁ nz) left)
    | weaken b p hp next =>
      exact majorizerBuild (.weaken _ _ (p.concat a₀) (p.concatNonempty a₀ hp)
        (rec b (p.rawCalls hp) y hv next))
    | repetition q eq b p hp next =>
      rw [eq] at hc
      exact majorizerBuild (.repetition _ _ hc _ (p.concat a₀) (p.concatNonempty a₀ hp)
        (rec b (p.rawCalls hp) q (C.repValid hv eq) next))
    | ordinary premise eq b hb shape ne children =>
      rw [eq] at hc
      have form : rawConcat a₀ a₁=successorTerm (rawConcat a₀ b) := by
        rw [shape]
        exact rawConcatAssoc a₀ b oneTerm
      cases hs : (C.selected y).bind premise with
      | none =>
        simp [reductionHead,hs] at hc
        let p : Nat → Option H := fun n => (premise n).map (C.R x)
        have hne : ∃ n q,p n=some q := by
          obtain ⟨n,q,hn⟩ := ne
          exact ⟨n,C.R x q,by simp [p,hn]⟩
        have child (n : Nat) (q : H) (hn : p n=some q) :
            Majorizer H head (rawConcat a₀ b) q := by
          cases hp : premise n with
          | none => simp [p,hp] at hn
          | some r =>
            have eqr : C.R x r=q := by simpa [p,hp] using hn
            subst q
            exact rec b (successorCall shape) r (C.ordValid hv eq hp) (children n r hp)
        exact majorizerBuild (.ordinary _ p hc _ (rawConcatNonzero hb) form hne child)
      | some q =>
        let n := (C.selected y).getD 0
        have hn : C.selected y=some n := by
          cases hp : C.selected y with
          | none => simp [hp] at hs
          | some k => simp [n,hp]
        have hp : premise n=some q := by simpa [hn] using hs
        simp [reductionHead,hs] at hc
        let p := orientedChildren (C.swap y) (C.J (C.invertIndex y) x) (C.R x q)
        have l : Majorizer H head (rawConcat a₀ b) (C.J (C.invertIndex y) x) :=
          majorizerBuild (.weaken _ _ (leftDelete a₀ b) (leftDeleteNonempty a₀ b hb)
            (C.inversion a₀ x y premise n q hv eq hn hp left))
        have r : Majorizer H head (rawConcat a₀ b) (C.R x q) :=
          rec b (successorCall shape) q (C.ordValid hv eq hp) (children n q hp)
        have child (i : Nat) (v : H) (hi : p i=some v) :
            Majorizer H head (rawConcat a₀ b) v := by
          cases hswap : C.swap y
          · change orientedChildren (C.swap y) _ _ i=some v at hi
            rw [hswap] at hi
            cases i with
            | zero =>
              have h : C.J (C.invertIndex y) x=v := Option.some.inj hi
              exact h ▸ l
            | succ i =>
              cases i with
              | zero =>
                have h : C.R x q=v := Option.some.inj hi
                exact h ▸ r
              | succ i => cases hi
          · change orientedChildren (C.swap y) _ _ i=some v at hi
            rw [hswap] at hi
            cases i with
            | zero =>
              have h : C.R x q=v := Option.some.inj hi
              exact h ▸ r
            | succ i =>
              cases i with
              | zero =>
                have h : C.J (C.invertIndex y) x=v := Option.some.inj hi
                exact h ▸ l
              | succ i => cases hi
        have hne : ∃ n q,p n=some q := by
          cases hswap : C.swap y
          · exact ⟨0,C.J (C.invertIndex y) x,by simp [p,orientedChildren,hswap,twoChildren]⟩
          · exact ⟨0,C.R x q,by simp [p,orientedChildren,hswap,twoChildren]⟩
        exact majorizerBuild (.ordinary _ p hc _ (rawConcatNonzero hb) form hne child)
    | high μ special eligible premise eq dom sp ge =>
      rw [eq] at hc
      have hn : a₁≠.zero := by intro h; subst a₁; cases dom
      have domain : fundDomain (rawConcat a₀ a₁)=.high μ := by
        rw [fundDomainConcat a₀ a₁ hn,dom]
      refine majorizerBuild (.high _ μ (C.R x special) eligible (fun q => C.R x (premise q))
        hc domain ?_ ?_)
      · intro u hu
        rw [fundBranchConcat a₀ a₁ hn]
        exact rec _ (highBranchCall dom hu) special (C.specialValid hv eq) (sp u hu)
      · intro u hu q hq qw
        rw [fundBranchConcat a₀ a₁ hn]
        exact rec _ (highBranchCall dom hu) (premise q) (C.genuineValid hv eq hq)
          (ge u hu q hq qw)

#print axioms reductionMajorizer

end ParameterFreeReaders.Buchholz
