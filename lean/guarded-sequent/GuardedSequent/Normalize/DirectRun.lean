import GuardedSequent.Normalize.DirectFresh
/-! Total correctness of the deterministic evaluator. In the cut case
the consumer is evaluated with the producer suspended; contraction is
ordinary reuse of this closure. There is no proof enumeration. -/
namespace RichGentzen.Direct
open Signed
open Internal (paint Sorted opened)
variable {k : Nat} {C : Br} {p : CutTree}

theorem validProof (w : Sorted k C) (d : p.check k C = true) : Valid k C p := by
  induction p generalizing C <;> simp only [Internal.CutTree.check,Bool.and_eq_true,decide_eq_true_eq] at d
  case bot =>
    intro ρ B h _ g
    exact Pole.go rfl (F.P.run (X:=F.bot k) (g _ d) (n:=.stop) (by intro _ _ _ l; contradiction))
  case clash x y =>
    intro ρ B h _ g
    exact Pole.go rfl (F.P.run (X:=truth ρ (.ap x y)) (g _ d.1) (g _ d.2))
  case clashE t =>
    intro ρ B h r g
    have u := g _ d.2
    rw [atSign,ground r (w _ d.2)] at u
    exact Pole.go rfl ((equation w r g d.1).run u)
  case impossible x t =>
    intro ρ B h r g
    have u := equation w r g d.1
    rw [d.2] at u
    exact Pole.go rfl (u.run (F.contradiction (paint (visible ρ) x)))
  case notT a _ ih =>
    have u : OK k [] (.neg a) .fm := w _ d.1
    cases u with
    | neg e =>
      intro ρ B h r g
      exact Pole.go rfl (ih (w.moreNeg e) d.2 _ _ _ r
        (g.cons (m:=neg a) (F.P.unflip (X:=truth ρ a) (g _ d.1))))
  case notF a _ ih =>
    have u : OK k [] (.neg a) .fm := w _ d.1
    cases u with
    | neg e =>
      intro ρ B h r g
      exact Pole.go rfl (ih (w.morePos e) d.2 _ _ _ r
        (g.cons (m:=pos a) (F.N.flip (X:=truth ρ a) (g _ d.1))))
  case andT a b _ ih =>
    have u : OK k [] (.conj a b) .fm := w _ d.1
    cases u with
    | conj e f =>
      intro ρ B h r g
      have l : ((truth ρ a).conj (truth ρ b)).P B (h (pos (.conj a b))) := g _ d.1
      exact Pole.go rfl (ih ((w.morePos f).morePos e) d.2 _ _ _ r
        ((g.cons (m:=pos b) l.right).cons (m:=pos a) l.left))
  case andF a b p q ih jh =>
    have u : OK k [] (.conj a b) .fm := w _ d.1.1
    cases u with
    | conj e f =>
      intro ρ B h r g
      have l := (ih (w.moreNeg e) d.1.2).conclude r g
      have z := (jh (w.moreNeg f) d.2).conclude r g
      exact Pole.go rfl (((truth ρ (.conj a b)).pos ⟨_,_,rfl,l,z⟩).run (g _ d.1.1))
  case allT i a t _ ih =>
    have u : OK k [] (.all i a) .fm := w _ d.1.1
    have v := OK.ofCheck d.1.2
    cases u with
    | all _ e => exact validAllT d.1.1 e v (ih (w.morePos (opened e v)) d.2)
  case fresh i a n _ ih =>
    have u : OK k [] (.all i a) .fm := w _ d.1.1
    cases u with
    | all b e => exact validFresh d.1.1 d.1.2 b e (ih (w.moreNeg (opened e (.p b))) d.2)
  case betaT i a t p ih =>
    have u : OK k [] (.ap (.abs i a) t) .fm := w _ d.1
    intro ρ B h r g
    have b := beta r (padded k) u
    refine Pole.go (b:=runRule (visible ρ) h (.betaT i a t p)) rfl
      (ih (w.morePos b.1) d.2 _ _ _ r (g.cons ?_))
    rw [atSign,truth,←b.2]; exact g _ d.1
  case betaF i a t p ih =>
    have u : OK k [] (.ap (.abs i a) t) .fm := w _ d.1
    intro ρ B h r g
    have b := beta r (padded k) u
    refine Pole.go (b:=runRule (visible ρ) h (.betaF i a t p)) rfl
      (ih (w.moreNeg b.1) d.2 _ _ _ r (g.cons ?_))
    rw [atSign,truth,←b.2]; exact g _ d.1
  case thin D _ ih =>
    have i : D ⊆ C := fun _ e => of_decide_eq_true ((List.all_eq_true.mp d.1) _ e)
    intro ρ B h r g
    exact Pole.go rfl (ih (fun _ l => w _ (i l)) d.2 ρ B h r (fun _ l => g _ (i l)))
  case cut a _ _ ih jh =>
    have e := OK.ofCheck d.1.1
    intro ρ B h r g
    exact Pole.go rfl (jh (w.morePos e) d.2 _ _ _ r
      (g.cons (m:=pos a) ((ih (w.moreNeg e) d.1.2).conclude r g)))

theorem stabilized (d : p.audit k C = true) :
    ∃ m t, Tree.audit k C t = true ∧ ∀ n, m ≤ n → normalizeFor n C p = some t := by
  simp only [Internal.CutTree.audit,Bool.and_eq_true,well_iff] at d
  have w : Sorted k C := d.1
  have z := validProof w d.2 (free k) C neutral (freeOK k) (by
    intro m e
    cases m with
    | pos a => exact (own (w _ e)).positive e
    | neg a => exact (own (w _ e)).negative e)
  rw [visible_free] at z
  obtain ⟨m,t,v,l⟩ := z
  exact ⟨m,t,by simp [Tree.audit,well_iff,v,show typed k C from d.1],l⟩

#print axioms validProof
#print axioms stabilized
end RichGentzen.Direct
