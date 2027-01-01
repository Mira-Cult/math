import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCompile
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked Aperture.Graded

/-- Every successful actual Build has the precise child forms used by
the compiler; only the actual board's refusal branch is excluded. -/
def MoveFacts (m d : Nat) (q : Plan) (a : Nat) : Move → Prop
 | .pick i => q.has i
 | .bind r => q.fuel>0 ∧ q.childBind=some r ∧ r.valid m d
 | .feed r s => q.fuel>0 ∧ r=q.child (.arr s.goal q.goal) ∧
      s=q.child s.goal ∧ r.valid m d ∧ s.valid m d
 | .seal r _ =>
   q.fuel>0 ∧ r=q.child r.goal ∧ r.valid m d ∧
    ∃ b, r.goal.body=some b ∧
      let D := (Form.get d (d+1) (Form.get d (d+1) (a/5)).2).1
      D.fits q.depth ∧ q.goal=Form.plug D b
 | .replay r => q.fuel>0 ∧ r=q.child r.goal ∧ r.valid m d ∧
   q.depth>0 ∧ r.goal.body=some q.goal

theorem positiveNonpick {q : Plan} {d a : Nat} {raw : Action Nat Nat}
    (h : (clock 0 d).select q.fuel q.pool.length a=raw)
    (hn : ∀ i, raw≠.pick i) : q.fuel>0 := by
  cases hf : q.fuel with
  | zero => rw [hf] at h; exact False.elim (hn _ h.symm)
  | succ n => omega

theorem buildFacts {q : Plan} {m d a : Nat} {v : Move}
    (h : q.build m d q.pool.length a=some v) :
    MoveFacts m d q a v := by
  unfold Plan.build at h
  dsimp only at h
  split at h
  · rename_i enabled
    generalize hr : (clock 0 d).select q.fuel q.pool.length a=raw at h
    cases raw with
    | pick i =>
      simp only [Plan.choice] at h
      split at h
      · rename_i hp
        cases h
        exact (q.matching).mp hp
      · contradiction
    | bind p =>
      have hn := positiveNonpick hr (by intro i e; cases e)
      simp only [Plan.choice] at h
      cases hb : q.childBind with
      | none => simp [hb] at h
      | some r =>
        rw [hb] at h
        change (if r.valid m d then some (.bind r) else none)=some v at h
        split at h
        · rename_i hv; cases h
          exact ⟨hn,hb,hv⟩
        · contradiction
    | feed p t =>
      have hn := positiveNonpick hr (by intro i e; cases e)
      simp only [Plan.choice] at h
      split at h
      · rename_i hv
        cases h
        exact ⟨hn,rfl,rfl,((Bool.and_eq_true _ _).mp hv).1,((Bool.and_eq_true _ _).mp hv).2⟩
      · contradiction
    | «seal» p w =>
      have hn := positiveNonpick hr (by intro i e; cases e)
      simp only [Plan.choice] at h
      generalize hf : Form.get d (d+1) (a/5)=fy at h
      obtain ⟨f,y⟩:=fy
      cases hb : f.body with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change (if (q.child f).valid m d && q.canSeal m d f (Form.get d (d+1) y).1 b then
          if ht : b.wire.height≤d then some (.seal (q.child f) ⟨d,b.wire,ht⟩) else none else none)=some v at h
        split at h
        · rename_i hv
          split at h
          · rename_i _hw
            cases h
            obtain ⟨hc,hs⟩:=(Bool.and_eq_true _ _).mp hv
            simp only [Plan.canSeal,Bool.and_eq_true,decide_eq_true_eq] at hs
            refine ⟨hn,rfl,hc,b,hb,?_⟩
            rw [hf]
            exact ⟨(Form.checked.mp hs.1.1).1,hs.2⟩
          · contradiction
        · contradiction
    | replay p =>
      have hn := positiveNonpick hr (by intro i e; cases e)
      simp only [Plan.choice] at h
      cases hb : (Form.get d (d+1) (a/5)).1.body with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change (if (q.child (Form.get d (d+1) (a/5)).1).valid m d && q.canReplay (Form.get d (d+1) (a/5)).1 b then some (.replay (q.child (Form.get d (d+1) (a/5)).1)) else none)=some v at h
        split at h
        · rename_i hv
          cases h
          obtain ⟨hc,hs⟩:=(Bool.and_eq_true _ _).mp hv
          simp only [Plan.canReplay,Bool.and_eq_true,decide_eq_true_eq] at hs
          exact ⟨hn,rfl,hc,hs.1.1,hs.2.symm ▸ hb⟩
        · contradiction
  · contradiction

theorem poolPickExact {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es)
    (i : Nat) (a : Form) :
    (p.pick i a).isSome = (es[i]?).any (Entry.offers a) := by
 induction p generalizing i with
 | nil => cases i <;> rfl
 | dead p ih => cases i with | zero => rfl | succ i => exact ih _
 | port x f p ih =>
   cases i with
   | zero =>
     simp only [PoolArgs.pick,List.getElem?_cons_zero,Option.any_some,Entry.offers]
     by_cases h : a=.out
     · simp [h]
     · by_cases h' : a=Form.request
       · subst a; rfl
       · simp [h,h']
   | succ i=>exact ih _
 | val x p ih =>
   cases i with
   | zero =>
     simp only [PoolArgs.pick,List.getElem?_cons_zero,Option.any_some,Entry.offers]
     split <;> simp_all
   | succ i=>exact ih _

#print axioms buildFacts
#print axioms poolPickExact
end Aperture.Graded.Port.DirectReader
