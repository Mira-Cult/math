import ParameterFreeReaders.BuchholzDegreeReduction

namespace ParameterFreeReaders.Buchholz

def oneChild {H : Type} (q : H) : Nat → Option H
  | 0 => some q
  | _+1 => none

theorem RestrictedPath.emptyEq {a b : Term} (p : RestrictedPath a b) (h : p.indices=[]) :
    a=b := by
  cases p with
  | same => rfl
  | step => cases h

theorem highToNumeralNonempty (ν : Nat) (hν : 0<ν) (b : Term) (n : Nat) :
    (highToNumeral ν hν b n).indices≠[] := by
  intro hn
  have he := (highToNumeral ν hν b n).emptyEq hn
  cases n with
  | zero => cases he
  | succ n =>
    change Term.cons ν b .zero=Term.cons 0 .zero (rawRepeat 0 .zero n) at he
    have hi := (Term.cons.inj he).1
    omega

theorem successorTwice (t : Term) :
    rawConcat t (numeralWord 2)=successorTerm (successorTerm t) :=
  rawConcatAssoc t oneTerm oneTerm

def principalSubPath {a b : Term} (ν : Nat) (hν : 0<ν) (shape : a=successorTerm b) :
    RestrictedPath (D ν a) (successorTerm (successorTerm (D ν b))) :=
  shape.symm ▸ (principalSubstitutionPath ν hν b).castEnd (successorTwice _)

theorem principalSubNonempty {a b : Term} (ν : Nat) (hν : 0<ν) (shape : a=successorTerm b) :
    (principalSubPath ν hν shape).indices≠[] := by
  subst a
  simp [principalSubPath,RestrictedPath.castEndIndices,principalSubstitutionPath,RestrictedPath.indices]

def substitutionHead {H K : Type} (S : K → H → H) (conj : H → H → H)
    (ctx : K) (childContext : Nat → K) (identity : H) (principal : Bool) :
    SourceHead H → SourceHead H
  | .axiom => .axiom
  | .repetition q => .repetition (S ctx q)
  | .ordinary premise =>
    if principal then
      match premise 0 with
      | some q => .ordinary (oneChild (conj (S (childContext 0) q) identity))
      | none => .ordinary (fun n => (premise n).map (S (childContext n)))
    else .ordinary (fun n => (premise n).map (S (childContext n)))
  | .high μ s eligible premise =>
    .high μ (S ctx s) eligible (fun q => S ctx (premise q))

/-- Local source equations of S. At a selected ordinary rule the recursive
selected formula context is changed according to its actual minor formulas.
The principal closure introduces an actual disjunction/conjunction and
finite identity proof. No fixed-context assumption is made. -/
structure SubstitutionSource (H K : Type) (head : H → SourceHead H) (ν : Nat) where
  S : K → H → H
  childContext : K → H → Nat → K
  conj : K → H → H → H → H
  identity : K → H → H
  principal : K → H → Bool
  valid : K → H → Prop
  headEq : ∀ ctx h, valid ctx h → head (S ctx h)=
    substitutionHead S (conj ctx h) ctx (childContext ctx h) (identity ctx h) (principal ctx h) (head h)
  conjHead : ∀ ctx h x y, head (conj ctx h x y)=.ordinary (twoChildren x y)
  repValid : ∀ {ctx h q}, valid ctx h → head h=.repetition q → valid ctx q
  ordValid : ∀ {ctx h p n q}, valid ctx h → head h=.ordinary p → p n=some q →
    valid (childContext ctx h n) q
  highBound : ∀ {ctx h μ s eligible p}, valid ctx h → head h=.high μ s eligible p → μ<ν
  specialValid : ∀ {ctx h μ s eligible p}, valid ctx h → head h=.high μ s eligible p → valid ctx s
  genuineValid : ∀ {ctx h μ s eligible p q}, valid ctx h → head h=.high μ s eligible p →
    eligible q → valid ctx (p q)
  principalChild : ∀ {ctx h p}, valid ctx h → head h=.ordinary p → principal ctx h=true →
    ∃ q,p 0=some q
  finiteIdentity : ∀ ctx h, valid ctx h →
    (n : Nat) × Majorizer H head (numeralWord n) (identity ctx h)

/-- The S transform computes all actual child majorizers. The principal
closure uses the original premise and the finite identity construction,
with exactly two new ordinary inference layers. -/
def substitutionMajorizer {H K : Type} {head : H → SourceHead H} {ν : Nat} (hν : 0<ν)
    (Ssrc : SubstitutionSource H K head ν) : (a : Term) → (ctx : K) → (h : H) → Ssrc.valid ctx h →
      Majorizer H head a h → Majorizer H head (D ν a) (Ssrc.S ctx h) :=
  rawCallsWellFounded.fix fun a rec ctx h hv w => by
    have hc := Ssrc.headEq ctx h hv
    cases E : majorizerView w with
    | «axiom» eq nz =>
      rw [eq] at hc
      exact majorizerBuild (.axiom _ hc (by intro h; cases h))
    | weaken b p hp next =>
      exact majorizerWeaken (p.wrap ν) (p.wrapNonempty ν hp)
        (rec b (p.rawCalls hp) ctx h hv next)
    | repetition q eq b p hp next =>
      rw [eq] at hc
      exact majorizerBuild (.repetition _ _ hc _ (p.wrap ν) (p.wrapNonempty ν hp)
        (rec b (p.rawCalls hp) ctx q (Ssrc.repValid hv eq) next))
    | ordinary premise eq b hb shape ne children =>
      rw [eq] at hc
      cases hk : Ssrc.principal ctx h with
      | false =>
        simp [substitutionHead,hk] at hc
        let p : Nat → Option H := fun n => (premise n).map (Ssrc.S (Ssrc.childContext ctx h n))
        have hne : ∃ n q,p n=some q := by
          obtain ⟨n,q,hn⟩ := ne
          exact ⟨n,Ssrc.S (Ssrc.childContext ctx h n) q,by simp [p,hn]⟩
        have child (n : Nat) (q : H) (hn : p n=some q) :
            Majorizer H head (D ν b) q := by
          cases hp : premise n with
          | none => simp [p,hp] at hn
          | some r =>
            have eqr : Ssrc.S (Ssrc.childContext ctx h n) r=q := by simpa [p,hp] using hn
            subst q
            exact rec b (successorCall shape) (Ssrc.childContext ctx h n) r (Ssrc.ordValid hv eq hp) (children n r hp)
        let out : Majorizer H head (successorTerm (D ν b)) (Ssrc.S ctx h) :=
          majorizerBuild (.ordinary _ p hc (D ν b) (by intro h; cases h) rfl hne child)
        exact majorizerWeaken (ordinaryLiftPath ν shape) (ordinaryLiftNonempty ν shape) out
      | true =>
        cases hp : premise 0 with
        | none =>
          exfalso
          obtain ⟨q,hq⟩ := Ssrc.principalChild hv eq hk
          rw [hp] at hq
          cases hq
        | some q =>
          simp [substitutionHead,hk,hp] at hc
          let L := D ν b
          let premiseW := rec b (successorCall shape) (Ssrc.childContext ctx h 0) q (Ssrc.ordValid hv eq hp) (children 0 q hp)
          let id := Ssrc.finiteIdentity ctx h hv
          let idW : Majorizer H head L (Ssrc.identity ctx h) :=
            majorizerWeaken (highToNumeral ν hν b id.1) (highToNumeralNonempty ν hν b id.1) id.2
          let conjP := twoChildren (Ssrc.S (Ssrc.childContext ctx h 0) q) (Ssrc.identity ctx h)
          have conjChild (n : Nat) (r : H) (hn : conjP n=some r) :
              Majorizer H head L r := by
            cases n with
            | zero =>
              have h := Option.some.inj hn
              exact h ▸ premiseW
            | succ n =>
              cases n with
              | zero =>
                have h := Option.some.inj hn
                exact h ▸ idW
              | succ n => cases hn
          let conjW : Majorizer H head (successorTerm L) (Ssrc.conj ctx h (Ssrc.S (Ssrc.childContext ctx h 0) q) (Ssrc.identity ctx h)) :=
            majorizerBuild (.ordinary _ conjP (Ssrc.conjHead ctx h _ _) L (by intro h; change D ν b=.zero at h; cases h)
              rfl ⟨0,_,rfl⟩ conjChild)
          let disjP := oneChild (Ssrc.conj ctx h (Ssrc.S (Ssrc.childContext ctx h 0) q) (Ssrc.identity ctx h))
          have disjChild (n : Nat) (r : H) (hn : disjP n=some r) :
              Majorizer H head (successorTerm L) r := by
            cases n with
            | zero =>
              have h := Option.some.inj hn
              exact h ▸ conjW
            | succ n => cases hn
          let out : Majorizer H head (successorTerm (successorTerm L)) (Ssrc.S ctx h) :=
            majorizerBuild (.ordinary _ disjP hc (successorTerm L)
              (rawConcatNonzero (by intro h; cases h)) rfl ⟨0,_,rfl⟩ disjChild)
          exact majorizerWeaken (principalSubPath ν hν shape) (principalSubNonempty ν hν shape) out
    | high μ special eligible premise eq dom sp ge =>
      rw [eq] at hc
      have hl := Ssrc.highBound hv eq
      refine majorizerBuild (.high _ μ (Ssrc.S ctx special) eligible
        (fun q => Ssrc.S ctx (premise q)) hc (retainedHighDomain dom hl) ?_ ?_)
      · intro u hu
        rw [retainedHighBranch dom hl]
        exact rec _ (highBranchCall dom hu) ctx special (Ssrc.specialValid hv eq) (sp u hu)
      · intro u hu q hq qw
        rw [retainedHighBranch dom hl]
        exact rec _ (highBranchCall dom hu) ctx (premise q)
          (Ssrc.genuineValid hv eq hq) (ge u hu q hq qw)

#print axioms substitutionMajorizer

end ParameterFreeReaders.Buchholz
