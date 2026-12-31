import ParameterFreeReaders.BuchholzMajorization

namespace ParameterFreeReaders.Buchholz

def inversionHead {H : Type} (J : H → H) (selected : Option Nat) :
    SourceHead H → SourceHead H
  | .axiom => .axiom
  | .repetition q => .repetition (J q)
  | .ordinary premise =>
    match selected.bind premise with
    | some q => .repetition (J q)
    | none => .ordinary (fun n => (premise n).map J)
  | .high μ special eligible premise =>
    .high μ (J special) eligible (fun q => J (premise q))

/-- Syntactic inversion interface: a selected ordinary premise becomes
an actual repetition; otherwise the actual source head propagates.
Validity expresses the ordinary source condition for J_C^k. -/
structure InversionSource (H : Type) (head : H → SourceHead H) where
  J : H → H
  selected : H → Option Nat
  valid : H → Prop
  headEq : ∀ h, valid h → head (J h)=inversionHead J (selected h) (head h)
  repValid : ∀ {h q}, valid h → head h=.repetition q → valid q
  ordValid : ∀ {h p n q}, valid h → head h=.ordinary p → p n=some q → valid q
  specialValid : ∀ {h μ s E p}, valid h → head h=.high μ s E p → valid s
  genuineValid : ∀ {h μ s E p q}, valid h → head h=.high μ s E p → E q → valid (p q)

/-- J retains the incoming raw majorizer and realizes the actual source
inversion child, including its repetition when the principal is selected. -/
def inversionMajorizer {H : Type} {head : H → SourceHead H} (I : InversionSource H head) :
    (a : Term) → (h : H) → I.valid h →
      Majorizer H head a h → Majorizer H head a (I.J h) :=
  rawCallsWellFounded.fix fun a rec h hv w => by
    have hc := I.headEq h hv
    cases E : majorizerView w with
    | «axiom» eq nz =>
      rw [eq] at hc
      exact majorizerBuild (.axiom _ hc nz)
    | weaken b p hp next =>
      exact majorizerBuild (.weaken _ b p hp (rec b (p.rawCalls hp) h hv next))
    | repetition q eq b p hp next =>
      rw [eq] at hc
      exact majorizerBuild (.repetition _ _ hc _ p hp
        (rec b (p.rawCalls hp) q (I.repValid hv eq) next))
    | ordinary premise eq b hb shape ne children =>
      rw [eq] at hc
      cases hp : (I.selected h).bind premise with
      | some q =>
        let n := (I.selected h).getD 0
        have hn : premise n=some q := by
          cases hs : I.selected h with
          | none => simp [hs] at hp
          | some k => simpa [n,hs] using hp
        simp [inversionHead,hp] at hc
        exact majorizerBuild (.repetition _ _ hc b (successorPath shape)
          (successorPathNonempty shape)
          (rec b (successorCall shape) q (I.ordValid hv eq hn) (children n q hn)))
      | none =>
        simp [inversionHead,hp] at hc
        let p : Nat → Option H := fun n => (premise n).map I.J
        have hne : ∃ n q,p n=some q := by
          obtain ⟨n,q,hn⟩ := ne
          exact ⟨n,I.J q,by simp [p,hn]⟩
        have child (n : Nat) (q : H) (hn : p n=some q) :
            Majorizer H head b q := by
          cases hp : premise n with
          | none => simp [p,hp] at hn
          | some r =>
            have eqr : I.J r=q := by simpa [p,hp] using hn
            subst q
            exact rec b (successorCall shape) r (I.ordValid hv eq hp) (children n r hp)
        exact majorizerBuild (.ordinary _ p hc b hb shape hne child)
    | high μ s eligible p eq dom sp ge =>
      rw [eq] at hc
      exact majorizerBuild (.high _ μ (I.J s) eligible (fun q => I.J (p q)) hc dom
        (fun u hu => rec _ (highBranchCall dom hu) s (I.specialValid hv eq) (sp u hu))
        (fun u hu q hq qw =>
          rec _ (highBranchCall dom hu) (p q) (I.genuineValid hv eq hq)
            (ge u hu q hq qw)))

#print axioms inversionMajorizer

end ParameterFreeReaders.Buchholz
