import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedHostGrammar
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

theorem supportAdmitted {K : Codes} (G : Grammar K) {a b : Nat}
    (hb : admitted K b) (hs : support K a b) : admitted K a :=
  ((G.formation b).mp hb).2 _ hs

theorem supportBefore {K : Codes} (G : Grammar K) {a b : Nat}
    (hb : admitted K b) (hs : support K a b) : before K a b :=
  (G.comparison a b (supportAdmitted G hb hs) hb).mpr (.inr ⟨a,hs,.inl rfl⟩)

/-- Insertion witness extraction inside any support-closed old bank. If a fresh
admitted label q lies below an old b, descend through b's supports until
an old witness c satisfies the primary argument-comparison clause. -/
theorem oldCutWitness {K : Codes} (G : Grammar K) (P : Nat→Prop) (q b : Nat)
    (fresh : ¬P q) (oldAdmitted : ∀ t,P t→admitted K t)
    (closed : ∀ a b,P b→support K a b→P a)
    (hq : admitted K q) (hb : P b) (lt : before K q b) :
    ∃ c, P c ∧ (c=b∨before K c b) ∧ arg K q c ∧ ∀ s,support K s q→before K s c := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases (G.comparison q b hq (oldAdmitted b hb)).mp lt with h|⟨a,ha,h⟩
    · exact ⟨b,hb,.inl rfl,h.1,h.2⟩
    have pa := closed a b hb ha
    rcases h with eq|h
    · exact False.elim (fresh (eq.symm ▸ pa))
    · obtain ⟨c,pc,le,ac,sc⟩:=ih a (G.supportBound a b ha) pa h
      have ab:=supportBefore G (oldAdmitted b hb) ha
      have cb : before K c b := by
        rcases le with e|h
        · exact e.symm ▸ ab
        · exact G.trans _ _ _ h ab
      exact ⟨c,pc,.inr cb,ac,sc⟩

theorem oldCutExact {K : Codes} (G : Grammar K) (P : Nat→Prop) (q b : Nat)
    (fresh : ¬P q) (oldAdmitted : ∀ t,P t→admitted K t)
    (closed : ∀ a b,P b→support K a b→P a)
    (hq : admitted K q) (hb : P b) :
    before K q b ↔ ∃ c,P c∧(c=b∨before K c b)∧arg K q c∧∀ s,support K s q→before K s c := by
  constructor
  · exact oldCutWitness G P q b fresh oldAdmitted closed hq hb
  · rintro ⟨c,pc,le,ac,sc⟩
    have qc := (G.comparison q c hq (oldAdmitted c pc)).mpr (.inl ⟨ac,sc⟩)
    rcases le with e|h
    · exact e ▸ qc
    · exact G.trans _ _ _ qc h

#print axioms oldCutExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

