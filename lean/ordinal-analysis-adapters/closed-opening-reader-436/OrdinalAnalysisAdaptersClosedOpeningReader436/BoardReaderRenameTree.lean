import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderRename
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

theorem ConfigMatch.noDraw {c c'} (h : ConfigMatch c c')
    (hn : ∀ e k,c≠.eval .draw e k) : ∀ e k,c'≠.eval .draw e k := by
  intro e k he
  cases h with
  | @eval t a b s s' r hm hk =>
    cases t <;> simp [Term.rename] at he
    exact hn _ _ rfl
  | ret | call | loop => contradiction

theorem ConfigMatch.nextHead {op c c' d} (h : ConfigMatch c c')
    (hs : head op c=.next d) :
    ∃ d',head op c'=.next d' ∧ ConfigMatch d d' := by
  obtain ⟨_,hn,hp⟩:=headNextInfo op c d hs
  obtain ⟨d',hd',hm⟩:=h.next 0 (label_computes (private_label hp))
  have hn' := h.noDraw hn
  have hp' : privateNext op c'=some d' := by
    unfold ParameterFreeReaders.next at hd'
    split at hd'
    · exact False.elim (hn' _ _ rfl)
    · simpa using hd'
  have hnd : ¬doneConfig c' := by
    cases c' with
    | ret v k => cases k <;> first | exact id | simp [privateNext] at hp'
    | _ => exact id
  exact ⟨d',by rw [headGeneral _ _ hnd hn',hp'],hm⟩

theorem ConfigMatch.readerSimulation {op c c'} (h : ConfigMatch c c')
    (a : Acc (Step op) c) (b : Acc (Step op) c') :
    Sim ValMatch (readerTree op c a) (readerTree op c' b) := by
  induction a generalizing c' with
  | intro c hh ih =>
    cases e : head op c with
    | done v =>
      have hcv:=headDone op c v e
      subst c
      cases h with
      | ret hv hk =>
        cases hk
        rw [readerTreeDone,readerTreeDone]
        exact ⟨_,hv,.refl _⟩
    | draw es k =>
      have hcv:=headDraw op c es k e
      subst c
      cases h with
      | eval r he hk =>
        change Acc (Step op) (.eval .draw _ _) at b
        rw [readerTreeDraw]
        change Sim ValMatch (.node _) (readerTree op (.eval .draw _ _) b)
        rw [readerTreeDraw]
        apply Sim.pay id
        intro n
        exact ih _ (.draw (n:=n)) (.ret (.same _) hk) (b.inv .draw)
    | next d =>
      obtain ⟨d',ed',hm⟩:=h.nextHead e
      rw [readerTreeNext _ e,readerTreeNext _ ed']
      exact ih _ (headNext op c d e) hm (b.inv (headNext op c' d' ed'))
    | stuck =>
      rw [readerTreeStuck _ e]
      trivial

theorem tickSimulation {A : Type} {R : A→Value→Prop} {op : ParameterFreeReaders.Op}
    {p : Nat→ReturnTree A} (t : Term) (e : List Value)
    (ht : Acc (Step op) (.eval t e .done))
    (ha : Acc (Step op) (.eval (.app (.lam t.weaken) .draw) e .done))
    (h : ∀ n,Sim R (p n) (readerTree op (.eval t e .done) ht)) :
    Sim (fun a w=>∃ v,R a v ∧ ValMatch v w) (.node p) (readerTree op _ ha) := by
  rw [tickTree]
  apply Sim.pay id
  intro n
  have hb : Acc (Step op) (.eval t.weaken (.num n::e) .done) :=
    (((((ha.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta
  change Sim _ (p n) (totalReader op (.eval t.weaken (.num n::e) .done))
  rw [totalReaderAcc hb]
  exact Sim.trans (h n) (ConfigMatch.readerSimulation
    (.eval Nat.succ (EnvMatch.weaken _ _) .done) ht hb)

#print axioms ConfigMatch.readerSimulation
#print axioms tickSimulation
end Aperture.Graded.Port.DirectReader
