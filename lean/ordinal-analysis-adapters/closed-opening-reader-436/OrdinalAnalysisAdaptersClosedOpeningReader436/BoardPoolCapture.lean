import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPoolRelation
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderBinderCapture
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem padAfterQuiet {op : ParameterFreeReaders.Op} {t : Term} {e : List Value} {v : Value}
    (A : Form) (h : QuietPath op (.eval t e .done) (.ret v .done)) :
    QuietPath op (.eval (.app (padRaw A) t) e .done) (.ret (padValue A e v) .done) := by
  rw [padBodyExact]
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact (h.append (.fn (.lam (padBody A) e) .done)).trans (.step rfl (quietPadValue op A e v))

theorem paddedReadQuiet {Γ : List Ty} {A : Form} {op : ParameterFreeReaders.Op} {e : List Value} {v : Value}
    {z : Nat} (hA : A.fits z) (t : Checked Γ (valueType A))
    (h : QuietPath op (.eval t.term e .done) (.ret v .done)) :
    QuietPath op (.eval (app (appendEnv (pad A z hA) _) t).term e .done) (.ret (padValue A e v) .done) := by
  change QuietPath op (.eval (.app (pad A z hA).term t.term) e .done) _
  rw [padRawExact]
  exact padAfterQuiet A h

theorem poolRaiseQuiet {m d op r Q es xs vs Γ e} {T : Cell→Value→Prop}
    {p : PoolArgs Γ (es.map Entry.raise)}
    (hp : PoolRel m d op r Q es xs vs) (hq : ArgsQuiet op e p.args vs)
    (z : Nat) (hf : ∀ a,Entry.val a∈es→a.fits z)
    (stable : ∀ i,Stable (Q i)) (hT : Stable T) :
    ∃ us,PoolRel m d op (r+1) (extendSlots T Q) (es.map Entry.raise)
      (xs.map (.guard d (.shift 1) false)) us ∧
      ArgsQuiet op e (padPool p (z+1) (raisedPoolFits hf)).args us := by
  induction hp with
  | nil =>
    cases p
    exact ⟨[],.nil,.nil⟩
  | @dead es xs vs x hp ih =>
    cases p with
    | dead p =>
      obtain ⟨us,hu,hq'⟩:=ih hq (fun a ha=>hf a (List.mem_cons_of_mem _ ha))
      exact ⟨us,.dead _ hu,hq'⟩
  | @port es xs vs x v f hv hfv hp ih =>
    cases p with
    | port t u p =>
      cases hq with
      | cons htv hq =>
        cases hq with
        | cons htf hq =>
          obtain ⟨us,hu,hq'⟩:=ih hq (fun a ha=>hf a (List.mem_cons_of_mem _ ha))
          have rg := relatedRaise (A:=.out) (z:=z) (by rfl) stable hT hv e
          have rf := relatedRaise (A:=Form.request) (z:=z) (by rfl) stable hT hfv e
          exact ⟨v::padValue Form.request e f::us,.port rg rf hu,
            .cons (paddedReadQuiet (by rfl) t htv) (.cons (paddedReadQuiet (by rfl) u htf) hq')⟩
  | @val es xs vs x v A hv hp ih =>
    cases p with
    | val t p =>
      cases hq with
      | cons ht hq =>
        obtain ⟨us,hu,hq'⟩:=ih hq (fun a ha=>hf a (List.mem_cons_of_mem _ ha))
        have hA := hf A List.mem_cons_self
        have rA := relatedRaise hA stable hT hv e
        exact ⟨padValue A.raise e v::us,.val rA hu,.cons (paddedReadQuiet (raisedFits A z hA) t ht) hq'⟩

theorem freezePoolQuiet {m d op r Q Γ e} (es : List Entry) (xs : List Cell) (vs : List Value)
    (p : PoolArgs Γ (es.map Entry.raise))
    (hp : PoolRel m d op r Q (es.map Entry.raise) xs vs) (hq : ArgsQuiet op e p.args vs) :
    ∃ us,PoolRel m d op r Q (es.map Entry.freeze) xs us ∧ ArgsQuiet op e (freezePool p).args us := by
  induction es generalizing xs vs with
  | nil =>
    cases p
    cases hp
    exact ⟨[],.nil,.nil⟩
  | cons a es ih =>
    cases a with
    | dead =>
      cases p with
      | dead p =>
        cases hp with
        | dead x hp =>
          obtain ⟨us,hu,hq'⟩:=ih _ _ p hp hq
          exact ⟨us,.dead x hu,hq'⟩
    | port =>
      cases p with
      | port t u p =>
        cases hp with
        | port hv hf hp =>
          cases hq with
          | cons ht hq =>
            cases hq with
            | cons hu hq =>
              obtain ⟨us,hp',hq'⟩:=ih _ _ p hp hq
              exact ⟨us,.dead _ hp',hq'⟩
    | val a =>
      cases a <;> cases p <;> cases hp <;> cases hq
      all_goals
        rename_i t p x v rest hv hp ht hq
        obtain ⟨us,hp',hq'⟩:=ih _ _ t hp hq
        first | exact ⟨rest::us,.val hv hp',.cons ht hq'⟩ | exact ⟨us,.dead v hp',hq'⟩

#print axioms poolRaiseQuiet
#print axioms freezePoolQuiet
end Aperture.Graded.Port.DirectReader
