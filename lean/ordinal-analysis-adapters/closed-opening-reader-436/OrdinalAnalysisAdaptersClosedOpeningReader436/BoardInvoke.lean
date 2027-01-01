import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPortSimulation
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

inductive ArgsQuiet (op : ParameterFreeReaders.Op) {Γ : List Ty} (e : List Value) :
    {Δ : List Ty}→Args Γ Δ→List Value→Prop
 | nil : ArgsQuiet op e .nil []
 | cons {a : Ty} {as : List Ty} {x : Checked Γ a} {xs : Args Γ as} {v : Value} {vs : List Value} :
    QuietPath op (.eval x.term e .done) (.ret v .done) →
    ArgsQuiet op e xs vs → ArgsQuiet op e (.cons x xs) (v::vs)

theorem ArgsQuiet.lengthEq {op Γ e Δ} {xs : Args Γ Δ} {vs}
    (h : ArgsQuiet op e xs vs) : vs.length=Δ.length := by
  induction h <;> simp_all

theorem ArgsQuiet.append {op Γ e Δ E} {xs : Args Γ Δ} {ys : Args Γ E} {u v}
    (h : ArgsQuiet op e xs u) (k : ArgsQuiet op e ys v) :
    ArgsQuiet op e (xs.append ys) (u++v) := by
  induction h with
  | nil => exact k
  | cons hh _ ih => exact .cons hh ih

def closeRaw : Nat→Term→Term
 | 0,t=>t
 | n+1,t=>closeRaw n (.lam t)

def applyRaw {Γ Δ : List Ty} (xs : Args Γ Δ) (t : Term) : Term :=
 match xs with
 | .nil=>t
 | .cons x xs=>.app (applyRaw xs t) x.term

theorem closeEnvRaw {Γ : List Ty} {A : Ty} (pf : ∀ a∈Γ,a.parameterFree) (t : Checked Γ A) :
    (closeEnv Γ pf t).term=closeRaw Γ.length t.term := by
  induction Γ generalizing A with
  | nil => rfl
  | cons a as ih => exact ih _ _

theorem applyClosedRaw {Γ Δ : List Ty} {A : Ty} (xs : Args Γ Δ) (t : Checked Γ (abstractType Δ A)) :
    (applyClosed xs t).term=applyRaw xs t.term := by
  induction xs generalizing A with
  | nil=>rfl
  | @cons a as x xs ih =>
    change Checked Γ (abstractType as (.arr a A)) at t
    simp only [applyClosed,applyRaw,Checked.app]
    rw [ih t]

theorem invokeRaw {Γ Δ : List Ty} {A : Ty} (t : Checked Δ A) (pf : ∀ a∈Δ,a.parameterFree) (xs : Args Γ Δ) :
    (invoke t pf xs).term=applyRaw xs (closeRaw Δ.length t.term) := by
  rw [invoke,applyClosedRaw]
  exact congrArg (applyRaw xs) (closeEnvRaw pf t)

theorem invokeQuiet {op Γ e Δ} {xs : Args Γ Δ} {vs} (h : ArgsQuiet op e xs vs) (t : Term) :
    QuietPath op (.eval (applyRaw xs (closeRaw Δ.length t)) e .done)
      (.eval t (vs++e) .done) := by
  induction h generalizing t with
  | nil=>exact .refl _
  | @cons a as x xs v vs hx hs ih =>
    apply QuietPath.step rfl
    have hh := (ih (.lam t)).append (.arg x.term e .done)
    apply hh.trans
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    have h' := hx.append (.fn (.lam t (vs++e)) .done)
    apply h'.trans
    exact .step rfl (.step rfl (.refl _))

def appendRen (k n : Nat) (i : Nat) := if i<k then i else i+n

theorem appendEnvMatch (vs e : List Value) : EnvMatch (appendRen vs.length e.length) vs (vs++e) := by
  constructor
  · intro i hi
    have hge := List.getElem?_eq_none_iff.mp hi
    have he : ¬ i<vs.length := by omega
    simp only [appendRen,he,ite_false]
    apply List.getElem?_eq_none
    simp
    omega
  · intro i v hi
    have hlt := List.getElem?_eq_some_iff.mp hi
    have he : i<vs.length := hlt.choose
    exact ⟨v,by rw [show appendRen vs.length e.length i=i from by simp [appendRen,he],List.getElem?_append_left he]; exact hi,.same _⟩

theorem typedRenameFixed {Γ t A} (h : Typed Γ t A) (r : Nat→Nat)
    (fix : ∀ i,i<Γ.length→r i=i) : t.rename r=t := by
  induction h generalizing r with
  | @var Γ i A he hpf =>
    have hi : i<Γ.length := (List.getElem?_eq_some_iff.mp he).choose
    simp [Term.rename,fix i hi]
  | num | draw => rfl
  | lam hpf ht ih =>
    simp only [Term.rename]
    rw [ih]
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>simp [Ty.liftRen,fix i (by simpa using hi)]
  | app hf hx ihf ihx => simp [Term.rename,ihf _ fix,ihx _ fix]
  | gen hc ht ih => simp [Term.rename,ih _ (by simpa using fix)]
  | spec hA hB ht ih => simp [Term.rename,ih _ fix]
  | recur hn hz hs ihn ihz ihs => simp [Term.rename,ihn _ fix,ihz _ fix,ihs _ fix]
  | prim ht hu iht ihu => simp [Term.rename,iht _ fix,ihu _ fix]

theorem typedAppendMatch {Γ t A} (h : Typed Γ t A) (vs e : List Value) (hv : vs.length=Γ.length) :
    ConfigMatch (.eval t vs .done) (.eval t (vs++e) .done) := by
  have hm := appendEnvMatch vs e
  have he : t.rename (appendRen vs.length e.length)=t := typedRenameFixed h _ (by
    intro i hi
    simp [appendRen,hv,hi])
  have eq : Config.eval (t.rename (appendRen vs.length e.length)) (vs++e) .done=
     Config.eval t (vs++e) .done := congrArg (fun t=>Config.eval t (vs++e) .done) he
  exact eq ▸ ConfigMatch.eval _ hm .done

/-- Exact invocation: actual argument evaluations are private and
the body retains only its intended lexical free-variable meanings.
The additional captured environment may be present but is unread. -/
theorem invokeMatch {op Γ Δ A e} (t : Checked Δ A) (pf : ∀ a∈Δ,a.parameterFree)
    (xs : Args Γ Δ) (vs : List Value) (h : ArgsQuiet op e xs vs) :
    ∃ c,QuietPath op (.eval (invoke t pf xs).term e .done) c ∧ ConfigMatch (.eval t.term vs .done) c := by
  refine ⟨.eval t.term (vs++e) .done,?_,typedAppendMatch t.typed vs e h.lengthEq⟩
  rw [invokeRaw]
  exact invokeQuiet h t.term

#print axioms invokeMatch
end Aperture.Graded.Port.DirectReader
