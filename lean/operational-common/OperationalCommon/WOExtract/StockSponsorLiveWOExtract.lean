import OperationalCommon.WOPorts.StockSponsorLiveWOPorts


/-!
**Search terms** · all cut-free focused derivations give single-address
dialogues of their own tree. No first-failure, canonical-form or
reachability premise. Index, old and new values fixed at each leaf.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Dialogue

open Model (holds add substFm term)
open Batch (Oracle)
open Names (numeral)

variable {k : Nat} {p : PR 2} {t u : Tree Nat} {D : Ctx} {q : Z3Source.Seq}
  {a : Fm} {U V : Rounds.InputSet}


theorem next (p : PR 2) (d : Normal k D q t) : Next p q t := by
  induction d with
  | id _ =>
    intro U h a e u
    simp only [List.cons.injEq,and_true] at e
    subst_vars
    have m := (ask (add.mp h).1).1
    exact False.elim (by rw [m] at u; contradiction)
  | wkL _ _ ih => exact fun _ h => ih _ (add.mp h).2
  | ctrL _ ih =>
    intro U h
    exact ih U (add.mpr ⟨(add.mp h).1,h⟩)
  | unfocusL a _ ih =>
    intro U h
    exact ih U ((Model.insert a).mp h)
  | andL1 _ _ ih =>
    intro U h
    exact ih U (add.mpr ⟨left (add.mp h).1,(add.mp h).2⟩)
  | allL _ _ hw _ ih =>
    intro U h
    exact ih U (add.mpr ⟨useAll (add.mp h).1 hw,(add.mp h).2⟩)
  | @exR c s a w xs ys t _ h d ih =>
    intro U l b e _ u
    change Fm.ex s a :: ys = _ at e
    cases e
    cases w with
    | num x => exact discharge d ih l rfl (u x)
    | setVar => simp [Tm.has,Tm.ty] at h
  | exLOmega _ _ _ ih =>
    intro U h b e q r
    obtain ⟨_,n,j⟩ := ask (add.mp h).1
    refine ⟨n,fun x => ih x (cell U n x) (add.mpr ⟨j x,?_⟩) e q r⟩
    exact fun a v => ((add.mp h).2 a v).weaken fun _ g => g.1
  | refute | andR | impR | allR =>
    intro U l b e
    cases e

theorem dialogue (d : Normal k D (Cursor.goal p .start) t) :
    Reads p (fun _ => True) t := by
  apply discharge d (next p d) _ rfl (goal p)
  exact add.mpr ⟨⟨.start,fun g _ => packetHolds g⟩,by simp [Model.side]⟩

theorem noInsert {n : Nat} {a : Fm} {l : List Fm} : insertAt? n a l ≠ some [] := by
  cases n <;> cases l <;> simp [insertAt?]

theorem arrow (d : Normal k D ⟨[],[opened p]⟩ t) :
    Normal k D (Cursor.goal p .start) t := by
  cases d with
  | impR h => exact h
  | unfocusL e _ => exact False.elim (noInsert e)

theorem openProof (d : Normal k D ⟨[],[sentence p]⟩ t) :
    Normal k (D.push .real) (Cursor.goal p .start) t := by
  rw [shape] at d
  cases d with
  | allR _ _ h => exact arrow h
  | unfocusL e _ => exact False.elim (noInsert e)

theorem closed (d : Normal k D ⟨[],[sentence p]⟩ t) :
    Reads p (fun _ => True) t := dialogue (openProof d)

#print axioms dialogue
#print axioms closed

end Dialogue

end StockSponsor.Live.WOEditor
