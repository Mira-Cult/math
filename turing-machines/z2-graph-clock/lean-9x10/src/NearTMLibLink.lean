import NearWarmLink
import TMLib.Sparse

namespace NearTMLibLink
open TMLib.Stream TMLib.Sparse

theorem go_eq {C : Type} (M : WordEventSystem C Nat) (n : Nat) (c : C) :
    NearWarmLink.go M.step n c = (M.advance c n,M.wordFrom c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [NearWarmLink.goAdd,ih]
    simp [NearWarmLink.go,WordEventSystem.advance,WordEventSystem.wordFrom]

/-- Gives cofinal live marked output for the very same literal sparse
    machine when the four chart-specific witnesses are provided. -/
theorem recurrenceAndPaid (table : Table) (start : Nat)
    (p : NearWarmLink.Contract (step table) (.blank start))
    (live : ∀ h a c, p.G h a c → c.status=.running) :
    PRE0Recurs (system table start) ∧
      ∀ t, Paid table ((system table start).run t) := by
  let M := system table start
  have w (k : Nat) : ∃ t, k≤t ∧ M.emittedPrefix t = List.replicate k 0 ∧
        (M.run t).status = .running := by
    obtain ⟨t,d,bound,h,rel⟩ := NearWarmLink.blankPrefixes (step table) p k
    rw [show NearWarmLink.go (step table) t (.blank start) = (M.run t,M.emittedPrefix t)
        from go_eq M t M.initial] at h
    have he : M.run t = d := congrArg Prod.fst h
    exact ⟨t,bound,congrArg Prod.snd h,he.symm ▸ live _ _ _ rel⟩
  constructor
  · intro k
    obtain ⟨t,_,prefEq,_⟩ := w (k+1)
    refine ⟨List.replicate k 0,by simp,t,[],?_⟩
    rw [prefEq,List.replicate_add]
    simp
  · apply paidOnBlank_of_liveOnBlank
    intro t
    obtain ⟨b,tb,_,hb⟩ := w t
    exact run_live_of_later table start tb hb

#print axioms recurrenceAndPaid
end NearTMLibLink
