import ParameterFreeReaders.BuchholzMajorization

namespace ParameterFreeReaders.Buchholz

theorem RestrictedPath.wrapNonempty {t u : Term} (p : RestrictedPath t u) (σ : Nat)
    (hp : p.indices≠[]) : (p.wrap σ).indices≠[] := by
  cases p with
  | same => exact False.elim (hp rfl)
  | step => intro h; cases h

theorem retainedHighDomain {a : Term} {μ σ : Nat} (hd : fundDomain a=.high μ)
    (h : μ<σ) : fundDomain (D σ a)=.high μ := by
  have ha : a≠.zero := by intro h; subst a; cases hd
  rw [fundDomainD σ ha,hd]
  simp [FundDomain.collapse,h]

theorem retainedHighBranch {a : Term} {μ σ : Nat} (hd : fundDomain a=.high μ)
    (h : μ<σ) (u : Term) :
    fundBranch (D σ a) (.high u)=D σ (fundBranch a (.high u)) := by
  cases a with
  | zero => cases hd
  | cons k a t =>
    rw [D,fundBranch,hd]
    simp [h]

def ordinaryLiftPath {a b : Term} (σ : Nat) (shape : a=successorTerm b) :
    RestrictedPath (D σ a) (successorTerm (D σ b)) :=
  shape.symm ▸ ordinaryTransformPath σ b

theorem ordinaryLiftNonempty {a b : Term} (σ : Nat) (shape : a=successorTerm b) :
    (ordinaryLiftPath σ shape).indices≠[] := by
  subst a
  simp [ordinaryLiftPath,ordinaryTransformPath,RestrictedPath.indices]

/-- The exact exposed-head transformation of an outer Dσ. The collapsed
high branch advances to the child at q=Dμ(special), not to the special
child itself. -/
def collapseHead {H : Type} (Dsrc : Nat → H → H) (σ : Nat) :
    SourceHead H → SourceHead H
  | .axiom => .axiom
  | .repetition q => .repetition (Dsrc σ q)
  | .ordinary p => .ordinary (fun n => (p n).map (Dsrc σ))
  | .high μ s E p =>
    if μ<σ then .high μ (Dsrc σ s) E (fun q => Dsrc σ (p q))
    else .repetition (Dsrc σ (p (Dsrc μ s)))

/-- Finite-source interface to the D transform. These are the exact local
syntactic obligations (G,I), not a majorizer or rank assumption.
Instantiation by the actual finite ID source remains a separate theorem. -/
structure CollapseSource (H : Type) (head : H → SourceHead H) where
  Dsrc : Nat → H → H
  valid : Nat → H → Prop
  headEq : ∀ σ h, valid σ h → head (Dsrc σ h)=collapseHead Dsrc σ (head h)
  repValid : ∀ {σ h q}, valid σ h → head h=.repetition q → valid σ q
  ordValid : ∀ {σ h p n q}, valid σ h → head h=.ordinary p → p n=some q → valid σ q
  highSpecialValid : ∀ {σ h μ s E p}, valid σ h → head h=.high μ s E p →
      valid (if μ<σ then σ else μ) s
  highGenuineValid : ∀ {σ h μ s E p q}, valid σ h → head h=.high μ s E p →
      E q → valid σ (p q)
  collapseEligible : ∀ {σ h μ s E p}, valid σ h → head h=.high μ s E p →
      σ≤μ → E (Dsrc μ s)

def majorizerWeaken {H : Type} {head : H → SourceHead H} {a b : Term} {h : H}
    (p : RestrictedPath a b) (hp : p.indices≠[]) (w : Majorizer H head b h) :
    Majorizer H head a h := majorizerBuild (.weaken h b p hp w)

/-- Actual Dσ majorization transform, simultaneous in σ and the source
term. The high collapse invokes the original high-child callback twice
and recurses on the two genuine raw predecessors. -/
def collapseMajorizer {H : Type} {head : H → SourceHead H} (C : CollapseSource H head) :
    (a : Term) → (σ : Nat) → (h : H) → C.valid σ h →
      Majorizer H head a h → Majorizer H head (D σ a) (C.Dsrc σ h) :=
  rawCallsWellFounded.fix fun a rec σ h hv w => by
    have hc := C.headEq σ h hv
    cases E : majorizerView w with
    | «axiom» eq nz =>
      rw [eq] at hc
      exact majorizerBuild (.axiom _ hc (by intro h; cases h))
    | weaken b p hp next =>
      exact majorizerWeaken (p.wrap σ) (p.wrapNonempty σ hp)
        (rec b (p.rawCalls hp) σ h hv next)
    | repetition q eq b p hp next =>
      rw [eq] at hc
      exact majorizerBuild (.repetition _ _ hc _ (p.wrap σ) (p.wrapNonempty σ hp)
        (rec b (p.rawCalls hp) σ q (C.repValid hv eq) next))
    | ordinary premise eq b hb shape ne children =>
      rw [eq] at hc
      let p : Nat → Option H := fun n => (premise n).map (C.Dsrc σ)
      have hne : ∃ n q, p n=some q := by
        obtain ⟨n,q,hn⟩ := ne
        exact ⟨n,C.Dsrc σ q,by simp [p,hn]⟩
      have child (n : Nat) (q : H) (hn : p n=some q) :
          Majorizer H head (D σ b) q := by
        cases hp : premise n with
        | none => simp [p,hp] at hn
        | some r =>
          have eqr : C.Dsrc σ r=q := by simpa [p,hp] using hn
          subst q
          exact rec b (successorCall shape) σ r (C.ordValid hv eq hp) (children n r hp)
      let out : Majorizer H head (successorTerm (D σ b)) (C.Dsrc σ h) :=
        majorizerBuild (.ordinary _ p hc (D σ b) (by intro h; cases h) rfl hne child)
      exact majorizerWeaken (ordinaryLiftPath σ shape) (ordinaryLiftNonempty σ shape) out
    | high μ special eligible premise eq dom sp ge =>
      rw [eq] at hc
      by_cases hl : μ<σ
      · simp [collapseHead,hl] at hc
        have specialValid : C.valid σ special := by
          simpa [hl] using C.highSpecialValid hv eq
        refine majorizerBuild (.high _ μ (C.Dsrc σ special) eligible
          (fun q => C.Dsrc σ (premise q)) hc (retainedHighDomain dom hl) ?_ ?_)
        · intro u hu
          rw [retainedHighBranch dom hl]
          exact rec _ (highBranchCall dom hu) σ special specialValid (sp u hu)
        · intro u hu q hq qw
          rw [retainedHighBranch dom hl]
          exact rec _ (highBranchCall dom hu) σ (premise q)
            (C.highGenuineValid hv eq hq) (ge u hu q hq qw)
      · simp [collapseHead,hl] at hc
        have hs : σ≤μ := by omega
        have specialValid : C.valid μ special := by
          simpa [hl] using C.highSpecialValid hv eq
        let u₀ := highSeed μ
        let u₁ := D μ (fundBranch a (.high u₀))
        have hu₀ : ∃ c,u₀=D μ c := seedPrincipal μ
        have hu₁ : ∃ c,u₁=D μ c := ⟨_,rfl⟩
        let q := C.Dsrc μ special
        have qw : Majorizer H head u₁ q :=
          rec _ (highBranchCall dom hu₀) μ special specialValid (sp u₀ hu₀)
        have hq : eligible q := C.collapseEligible hv eq hs
        let child := rec _ (highBranchCall dom hu₁) σ (premise q)
          (C.highGenuineValid hv eq hq) (ge u₁ hu₁ q hq qw)
        let path : RestrictedPath (D σ a) (D σ (fundBranch a (.high u₁))) :=
          .step (collapsedHighStep σ μ a dom hs) (.same _)
        exact majorizerBuild (.repetition _ _ hc _ path (by intro h; cases h) child)

#print axioms collapseMajorizer

end ParameterFreeReaders.Buchholz
