import ArithmeticSemantics.Diagram.SoundMaps
/-!
**Search terms** · original Stock proof under a fresh real, de Bruijn depth extension,
identity renaming, arbitrary ambient sorts, inference unchanged. We adapt
the induction of Z3Source.infer_embedNext to extra depth at fixed length.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source

open Z3Source.Diagram.Ren

namespace Room

variable {c d : Ctx}

theorem push (e : Sound c d idMap) (s : SortTy) : Sound (c.push s) (d.push s) idMap := by
  simpa only [id_up] using e.upward s

theorem formula (e : Sound c d idMap) {a : Fm} (w : a.wf c = true) : a.wf d = true := by
  simpa only [id_fm] using e.fmOK w

theorem term (e : Sound c d idMap) {t : Tm} {s : SortTy} (w : t.has c s = true) :
    t.has d s = true := by
  simpa only [id_tm] using e.tmOK w

theorem side (e : Sound c d idMap) {q : Seq} (w : q.wf c = true) : q.wf d = true := by
  simp only [Seq.wf,Bool.and_eq_true,List.all_eq_true] at w ⊢
  exact ⟨fun x h => formula e (w.1 x h), fun x h => formula e (w.2 x h)⟩

theorem grow {p : Pf} {q : Seq} (e : Sound c d idMap) (h : infer c p = some q) :
    infer d p = some q := by
  induction p generalizing c d q with
  | botL => exact h
  | id a | ext a | pa a =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      first | rw [ite_eq_left (formula e w)] | rw [← ok e.1,ite_eq_left w]
      exact h
    · cases h
  | wkL a p ih | wkR a p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      rw [ite_eq_left (formula e w)]
      cases hp : infer c p with
      | none => simp [hp] at h
      | some qp => rw [hp] at h; rw [ih e hp]; exact h
    · cases h
  | ctrL p ih | ctrR p ih | unfocusL _ p ih | unfocusR _ p ih
  | negL p ih | negR p ih | impR p ih =>
    simp only [infer] at h ⊢
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp => rw [hp] at h; rw [ih e hp]; exact h
  | cut a p r i j | impL p r i j | orL p r i j | andR p r i j =>
    simp only [infer] at h ⊢
    first
    | split at h
      case isFalse => cases h
      rename_i w
      rw [ite_eq_left (formula e w)]
    | skip
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      cases hr : infer c r with
      | none => simp [hp,hr] at h
      | some qr => rw [hp,hr] at h; rw [i e hp,j e hr]; exact h
  | allL s _ _ p ih | exR s _ _ p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [← ok e.1,w.1.1,formula (push e s) w.1.2,term e w.2]
      cases hp : infer c p with
      | none => simp [hp] at h
      | some qp => rw [hp] at h; rw [ih e hp]; exact h
    · cases h
  | allR s _ _ p ih | exL s _ _ p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [← ok e.1,w.1.1,formula (push e s) w.1.2,side e w.2]
      cases hp : infer (c.push s) p with
      | none => simp [hp] at h
      | some qp => rw [hp] at h; rw [ih (push e s) hp]; exact h
    · cases h
  | comp _ _ | ind _ =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [← ok e.1,w.1,formula (push e _) w.2]
      exact h
    · cases h
  | eqRefl _ _ =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [← ok e.1,w.1,term e w.2]
      exact h
    · cases h
  | eqSubst _ _ _ _ =>
    simp only [infer] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [← ok e.1,w.1.1.1,term e w.1.1.2,term e w.1.2,formula (push e _) w.2]
      exact h
    · cases h

theorem empty {k : Nat} (s : SortTy) : Sound (Ctx.empty k) ((Ctx.empty k).push s) idMap := by
  refine ⟨(Ctx.push_length _ _).symm,?_⟩
  intro t ht i hi
  simp [Ctx.depth,Ctx.empty,List.getD,List.getElem?_replicate] at hi
  split at hi <;> simp_all

end Room

end StockSponsor.Live.WOEditor
