import SourceProofTransport.Common.FixedCompChoicePoint

namespace Aperture.Tier.FixedCompReturnedChoice.Repeated
open Aperture.Pure.Oracle (E Data Dialogue Eval Has Run initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source (fn dual ty)
open Aperture.Tier.Source.Tame (Check)

def makeLeft : E := .lam (.lam (.ret 8))
def loopBody : E := .bind handler
  (.bind (.call 8 0) (.bind makeLeft (.recN 6 0 1)))
def loopStep : E := .lam (.lam loopBody)
def afterLoop : E := .bind (.call 2 0) observeChoice

def client : E :=
  .bind Source.yes (.bind injectLeft (.bind (.bind (.ret 1) injectRight)
    (.bind (.call 3 1) (.bind loopStep (.bind (.call 1 0)
      (.bind .zero (.bind (.call 9 0) afterLoop)))))))

def primary : E := .bind (.lam client) ie
def program : E := .bind (.lam primary) ce

def typedObserve (γ : List Ty) : Check 0 (P::γ) observeChoice N :=
  .bind (a := Receiver) (.lam .zero)
    (.bind (.call (a := Receiver) rfl rfl)
      (.bind (a := Receiver) (.lam (.bind .zero (.succ rfl)))
        (.call (a := Receiver) rfl rfl)))

def loopHandler : Check 0 [P,N,fn Step (fn N P),P,P,Q,ty theta,Pkg,Oracle] handler Consumer :=
  .gen trivial (.lam (.lam (.lam (pointTyped _ _))))

def loopTyped : Check 0 [fn Step (fn N P),P,P,Q,ty theta,Pkg,Oracle] loopStep Step :=
  .lam (.lam (.bind loopHandler
    (.bind (.call (a := Consumer) rfl rfl)
      (.bind (a := Step) (.lam (.lam (.ret rfl))) (.recN rfl rfl rfl)))))

def clientTyped : Check 0 [Pkg,Oracle] (.lam client) (dual theta) :=
  .lam (.bind (Source.yesTyped _) (.bind (a := P) (.lam (.lam (.call (a := Q) rfl rfl)))
    (.bind (a := P) (.bind (.ret rfl) (.lam (.lam (.call (a := Q) rfl rfl))))
      (.bind (.call (a := P) rfl rfl)
        (.bind loopTyped (.bind (.call (a := Step) rfl rfl)
          (.bind .zero (.bind (.call (a := N) rfl rfl)
            (.bind (.call (a := N) rfl rfl) (typedObserve _))))))))))

def typed : Check 0 [Oracle] program N :=
  .bind (.lam (.bind clientTyped (indOffer.typed iF .nil (.add 0 rfl .nil))))
    (compOffer.typed cf .nil (.add 0 rfl .nil))

private theorem bindLeaf {ρ : OEnv} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k := fun _ => d) e ?_
  intro x hx
  cases hx
  exact k

def kC : Data := .clos primary initial
def provider : OEnv := extend kC initial
def comp : Data := .clos packBody provider
def envC : OEnv := extend comp initial
def kI : Data := .clos client envC
def envI : OEnv := extend kI envC
def offeredInd : Data := .clos (.lam (.lam (.recN 2 1 0))) envI
def e0 : OEnv := extend offeredInd envC
def eq0 : Data := .clos (.bind .zero (.call 1 0)) e0
def eE : OEnv := extend eq0 e0
def l : Data := Point.injected false eE
def eL : OEnv := extend l eE
def r : Data := Point.injected true (extend eq0 eL)
def eR : OEnv := extend r eL
def partialInd : Data := .clos (.lam (.recN 2 1 0)) (extend l envI)
def saved : OEnv := extend partialInd eR
def step : Data := .clos (.lam loopBody) saved
def eStep : OEnv := extend step saved
def ready : Data := .clos (.recN 2 1 0) (extend step (extend l envI))
def eReady : OEnv := extend ready eStep
def eZero : OEnv := extend (.num 0) eReady
def eReply (i : Nat) : OEnv := extend (.num i) eZero

def captured (tag : Bool) : OEnv := if tag then extend eq0 eL else eE
def payload (tag : Bool) : Data := Point.injected tag (captured tag)

def contour (i : Nat) (tag : Bool) : Point.Frame :=
  Point.frame provider saved i tag (captured tag)

theorem exact_captured_package (i : Nat) (tag : Bool) :
    (extend (Point.cb (contour i tag)) (Point.callEnv (contour i tag))) 8 = comp ∧
    Point.pkg (contour i tag) = comp ∧
    (Point.callEnv (contour i tag)) 0 = payload tag :=
  ⟨rfl,rfl,rfl⟩

def switched (i : Nat) (tag : Bool) : OEnv :=
  extend (.num tag.toNat) (extend (Point.cb (contour i tag)) (Point.callEnv (contour i tag)))

def make (i : Nat) (tag : Bool) : Data := .clos (.lam (.ret 8)) (switched i tag)
def afterSelect (i : Nat) (tag : Bool) : OEnv := extend (make i tag) (switched i tag)

theorem loop_changes_with_proof (i : Nat) (tag : Bool) :
    Eval (.invoke (.clos loopBody (extend (.num i) saved)) (payload tag))
      (.leaf (payload (!tag))) := by
  apply Eval.beta
  unfold loopBody
  apply bindLeaf (v := Point.cb (contour i tag)) .lam
  apply bindLeaf (v := .num tag.toNat)
  · exact Eval.call (Point.selects_after_In_Out provider saved i tag (captured tag))
  apply bindLeaf (v := make i tag) .lam
  apply Eval.recN (ρ := afterSelect i tag) (i := 6) (j := 0) (l := 1) (n := tag.toNat) rfl
  cases tag with
  | false => exact .base
  | true =>
    refine Eval.step (k := fun _ => .leaf l) Eval.base ?_
    intro a ha
    cases ha
    refine Eval.advance (k := fun _ => .leaf l)
      (show Eval (.invoke (make i true) (.num 0))
        (.leaf (.clos (.ret 8) (extend (.num 0) (switched i true)))) from .beta .lam) ?_
    intro k hk
    cases hk
    exact .beta .ret

theorem actual_switch (i : Nat) (tag : Bool) :
    Eval (.advance step i (payload tag)) (.leaf (payload (!tag))) := by
  refine Eval.advance (k := fun _ => .leaf (payload (!tag)))
    (show Eval (.invoke step (.num i)) (.leaf (.clos loopBody (extend (.num i) saved))) from
      .beta .lam) ?_
  intro f hf
  cases hf
  exact loop_changes_with_proof i tag

def parity : Nat → Bool
  | 0 => false
  | i+1 => !parity i

structure Receipt (i : Nat) : Type where
  methods : Point.Delivered (contour i (parity i))
  selected : Eval (.run observeChoice (Point.observed (contour i (parity i))))
    (.leaf (.num (parity i).toNat))
  spent : Eval (.advance step i (payload (parity i))) (.leaf (payload (parity (i+1))))

def row (i : Nat) : Receipt i :=
  ⟨Point.authentic _, Point.observe_injected provider saved i (parity i) (captured (parity i)),
    actual_switch i (parity i)⟩

theorem iter_proof_reentries (n : Nat) :
    Eval (.iter (payload false) step n) (.leaf (payload (parity n))) := by
  induction n with
  | zero => exact .base
  | succ i h =>
    refine Eval.step (k := fun _ => .leaf (payload (parity (i+1)))) h ?_
    intro x hx
    cases hx
    exact (row i).spent

theorem final_observer (ρ : OEnv) (tag : Bool) :
    Eval (.run observeChoice (extend (payload tag) ρ)) (.leaf (.num tag.toNat)) := by
  unfold observeChoice chooseLeft chooseRight
  apply bindLeaf (v := .clos .zero (extend (payload tag) ρ)) .lam
  cases tag with
  | false =>
    apply bindLeaf
      (v := .clos (.call 1 2) (extend (.clos .zero (extend (payload false) ρ)) eE))
      (.call (.beta .lam))
    apply bindLeaf Eval.lam
    exact .call (.beta (.call (.beta .zero)))
  | true =>
    apply bindLeaf
      (v := .clos (.call 0 2) (extend (.clos .zero (extend (payload true) ρ)) (extend eq0 eL)))
      (.call (.beta .lam))
    apply bindLeaf Eval.lam
    exact .call (.beta (.call (.beta (bindLeaf .zero (.succ rfl)))))

theorem after_actual (n : Nat) :
    Eval (.run afterLoop (eReply n)) (.leaf (.num (parity n).toNat)) := by
  unfold afterLoop
  apply bindLeaf (v := payload (parity n))
  · exact .call (.beta (.recN rfl (iter_proof_reentries n)))
  exact final_observer _ _

def expected : Dialogue := .read 0 (fun n => .leaf (.num (parity n).toNat))

theorem actual : Eval (.run program initial) expected := by
  unfold program
  apply bindLeaf (v := kC) .lam
  rw [exact_entries.1]
  apply bindLeaf (v := comp) .lam
  apply Eval.call
  apply Eval.beta
  unfold primary
  apply bindLeaf (v := kI) .lam
  rw [exact_entries.2]
  apply bindLeaf (v := offeredInd) .lam
  apply Eval.call
  apply Eval.beta
  unfold client
  apply bindLeaf (v := eq0) .lam
  apply bindLeaf (v := l) .lam
  apply bindLeaf (v := r)
  · exact bindLeaf (show Eval (.run (.ret 1) eL) (.leaf eq0) from .ret) .lam
  apply bindLeaf (v := partialInd) (.call (.beta .lam))
  apply bindLeaf (v := step) .lam
  apply bindLeaf (v := ready) (.call (.beta .lam))
  apply bindLeaf .zero
  have q : Eval (.run (.call 9 0) eZero) (.read 0 (fun i => .leaf (.num i))) :=
    .call (Eval.read (i := 0))
  apply Eval.bind (k := fun y => match y with
    | .num n => .leaf (.num (parity n).toNat)
    | _ => .leaf (.num 0)) q
  intro x hx
  cases hx with
  | @next _ _ i h =>
    cases h
    exact after_actual i

def source : Aperture.Tier.Native.Ask.Source 0 := ⟨program,typed.typing⟩
theorem exact_dialogue : source.tree = .read 0 (fun n => .answer (parity n).toNat) :=
  Aperture.Pure.Oracle.resultInjective (source.evaluates.unique actual)

/-- Under the exact same source and numeral index, the legal other
proof changes both the actual observer and the returned positive term. -/
theorem switched_output_is_not_old (tag : Bool) :
    payload (!tag) ≠ payload tag := by
  cases tag
  · intro h
    obtain ⟨shape,_⟩ := Data.clos.inj h
    cases shape
  · intro h
    obtain ⟨shape,_⟩ := Data.clos.inj h
    cases shape

theorem no_ignored_observer (i : Nat) (tag : Bool) (g : Aperture.Descent.Stream) :
    ¬ Run g (.advance step i (payload tag)) (payload tag) :=
  fun wrong => switched_output_is_not_old tag (((actual_switch i tag).runOn g).unique wrong)

theorem exact_two_switches :
    Eval (.advance step 0 l) (.leaf r) ∧ Eval (.advance step 1 r) (.leaf l) ∧
    (parity 2).toNat = 0 := ⟨(row 0).spent,(row 1).spent,rfl⟩

#print axioms exact_dialogue
#print axioms no_ignored_observer
#print axioms exact_two_switches

end Aperture.Tier.FixedCompReturnedChoice.Repeated
