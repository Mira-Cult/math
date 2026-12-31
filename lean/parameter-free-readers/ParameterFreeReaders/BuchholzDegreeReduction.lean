import ParameterFreeReaders.BuchholzReduction
import ParameterFreeReaders.BuchholzCollapseTransform

namespace ParameterFreeReaders.Buchholz

def degreeHead {H : Type} (E : H → H) (cut : H → H → H)
    (complex : Bool) : SourceHead H → SourceHead H
  | .axiom => .axiom
  | .repetition q => .repetition (E q)
  | .ordinary premise =>
    if complex then
      match premise 0,premise 1 with
      | some x,some y => .repetition (cut (E x) (E y))
      | _,_ => .ordinary (fun n => (premise n).map E)
    else .ordinary (fun n => (premise n).map E)
  | .high μ s eligible premise =>
    .high μ (E s) eligible (fun q => E (premise q))

/-- Source equations for the exposed cut-degree reduction. Complex cuts
have their actual two children, and the stored-cut transformer is a
concrete witness operation. -/
structure DegreeSource (H : Type) (head : H → SourceHead H) (ν : Nat) where
  E : H → H
  cut : H → H → H → H
  complex : H → Bool
  valid : H → Prop
  headEq : ∀ h, valid h → head (E h)=degreeHead E (cut h) (complex h) (head h)
  repValid : ∀ {h q}, valid h → head h=.repetition q → valid q
  ordValid : ∀ {h p n q}, valid h → head h=.ordinary p → p n=some q → valid q
  highBound : ∀ {h μ s eligible p}, valid h → head h=.high μ s eligible p → μ<ν
  specialValid : ∀ {h μ s eligible p}, valid h → head h=.high μ s eligible p → valid s
  genuineValid : ∀ {h μ s eligible p q}, valid h → head h=.high μ s eligible p → eligible q → valid (p q)
  complexChildren : ∀ {h p}, valid h → head h=.ordinary p → complex h=true →
    ∃ x y,p 0=some x ∧ p 1=some y
  cutWitness : ∀ a b h p x y, valid h → head h=.ordinary p → complex h=true →
    p 0=some x → p 1=some y → Majorizer H head a (E x) → Majorizer H head b (E y) →
      Majorizer H head (rawConcat a b) (cut h (E x) (E y))

def complexDegreePath {a b : Term} (ν : Nat) (shape : a=successorTerm b) :
    RestrictedPath (D ν a) (rawConcat (D ν b) (D ν b)) :=
  shape.symm ▸ (complexCutPath ν b).join (.step (successorRestricted _) (.same _))

theorem complexDegreeNonempty {a b : Term} (ν : Nat) (shape : a=successorTerm b) :
    (complexDegreePath ν shape).indices≠[] := by
  subst a
  simp [complexDegreePath,complexCutPath,RestrictedPath.join,RestrictedPath.indices]

/-- Actual E degree-reduction majorization including the complex cut,
whose new exposed head is a repetition of the actual stored cut. -/
def degreeMajorizer {H : Type} {head : H → SourceHead H} {ν : Nat}
    (Esrc : DegreeSource H head ν) : (a : Term) → (h : H) → Esrc.valid h →
      Majorizer H head a h → Majorizer H head (D ν a) (Esrc.E h) :=
  rawCallsWellFounded.fix fun a rec h hv w => by
    have hc := Esrc.headEq h hv
    cases E : majorizerView w with
    | «axiom» eq nz =>
      rw [eq] at hc
      exact majorizerBuild (.axiom _ hc (by intro h; cases h))
    | weaken b p hp next =>
      exact majorizerWeaken (p.wrap ν) (p.wrapNonempty ν hp)
        (rec b (p.rawCalls hp) h hv next)
    | repetition q eq b p hp next =>
      rw [eq] at hc
      exact majorizerBuild (.repetition _ _ hc _ (p.wrap ν) (p.wrapNonempty ν hp)
        (rec b (p.rawCalls hp) q (Esrc.repValid hv eq) next))
    | ordinary premise eq b hb shape ne children =>
      rw [eq] at hc
      cases hk : Esrc.complex h with
      | false =>
        simp [degreeHead,hk] at hc
        let p : Nat → Option H := fun n => (premise n).map Esrc.E
        have hne : ∃ n q,p n=some q := by
          obtain ⟨n,q,hn⟩ := ne
          exact ⟨n,Esrc.E q,by simp [p,hn]⟩
        have child (n : Nat) (q : H) (hn : p n=some q) :
            Majorizer H head (D ν b) q := by
          cases hp : premise n with
          | none => simp [p,hp] at hn
          | some r =>
            have eqr : Esrc.E r=q := by simpa [p,hp] using hn
            subst q
            exact rec b (successorCall shape) r (Esrc.ordValid hv eq hp) (children n r hp)
        let out : Majorizer H head (successorTerm (D ν b)) (Esrc.E h) :=
          majorizerBuild (.ordinary _ p hc (D ν b) (by intro h; cases h) rfl hne child)
        exact majorizerWeaken (ordinaryLiftPath ν shape) (ordinaryLiftNonempty ν shape) out
      | true =>
        have he := Esrc.complexChildren hv eq hk
        cases hx : premise 0 with
        | none =>
          exfalso
          obtain ⟨x,y,hx',hy⟩ := he
          rw [hx] at hx'
          cases hx'
        | some x =>
          cases hy : premise 1 with
          | none =>
            exfalso
            obtain ⟨x,y,hx',hy'⟩ := he
            rw [hy] at hy'
            cases hy'
          | some y =>
            simp [degreeHead,hk,hx,hy] at hc
            let w₀ := rec b (successorCall shape) x (Esrc.ordValid hv eq hx) (children 0 x hx)
            let w₁ := rec b (successorCall shape) y (Esrc.ordValid hv eq hy) (children 1 y hy)
            let out := Esrc.cutWitness _ _ h premise x y hv eq hk hx hy w₀ w₁
            exact majorizerBuild (.repetition _ _ hc _ (complexDegreePath ν shape)
              (complexDegreeNonempty ν shape) out)
    | high μ special eligible premise eq dom sp ge =>
      rw [eq] at hc
      have hl := Esrc.highBound hv eq
      refine majorizerBuild (.high _ μ (Esrc.E special) eligible
        (fun q => Esrc.E (premise q)) hc (retainedHighDomain dom hl) ?_ ?_)
      · intro u hu
        rw [retainedHighBranch dom hl]
        exact rec _ (highBranchCall dom hu) special (Esrc.specialValid hv eq) (sp u hu)
      · intro u hu q hq qw
        rw [retainedHighBranch dom hl]
        exact rec _ (highBranchCall dom hu) (premise q)
          (Esrc.genuineValid hv eq hq) (ge u hu q hq qw)

#print axioms degreeMajorizer

end ParameterFreeReaders.Buchholz
