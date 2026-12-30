import SourceProofTransport.Calculus.GentzenTypedEAncestry

namespace Aperture.Tier.GentzenTypedECompositional.Generated
open Aperture.Pure.Oracle (E Data Dialogue Eval Has IsValue)
open Aperture.Pure (extend)
open Scoped (Fit M EnvOK)

mutual
  inductive Born where
    | make (value : Data) (scopedOlder : Capture)
  inductive Capture where
    | empty
    | cons (old : Born) (rest : Capture)
end

mutual
  def Born.height : Born → Nat
    | .make _ cap => cap.height + 1
  def Capture.height : Capture → Nat
    | .empty => 0
    | .cons old rest => max old.height rest.height
end

def Born.value : Born → Data | .make w _ => w
def Born.captures : Born → Capture | .make _ cap => cap

inductive Capture.Pick : Capture → Nat → Born → Prop where
  | here {old tail} : Pick (.cons old tail) 0 old
  | there {old tail i selected} : Pick tail i selected → Pick (.cons old tail) (i+1) selected

theorem Capture.Pick.height {cs i b} (p : Capture.Pick cs i b) :
    b.height ≤ cs.height := by
  induction p with
  | here => exact Nat.le_max_left _ _
  | there prior ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem older_of_lexical_slot {caller callee : Born} {i : Nat}
    (path : Capture.Pick caller.captures i callee) : callee.height < caller.height := by
  cases caller with
  | make v holds => exact Nat.lt_succ_of_le path.height

/-- The type path may contain mutually nested Gen and Spec, but every
one of those wrappers denotes the same actual ranked value expression
and the same source birth. No credit or new origin is synthesized. -/
inductive View (k g : Nat) (ρ : Env) : List Ty → E → Ty → Born → Nat → Type where
  | direct {Γ e a o n} : IsValue e → Aperture.Pure.Oracle.atomic ρ e = o.value →
      Fit k g Γ e a n → View k g ρ Γ e a o n
  | gen {Γ e a o n j} : IsValue e →
      View k g ρ (Γ.map (rename (bump j))) e a o n →
      View k g ρ Γ e (.all j a) o 1
  | spec {Γ e a o n j} (u : Ty) : j ≤ g → IsValue e →
      View k g ρ Γ e (.all j a) o n →
      View k g ρ Γ e (inst j 0 u a) o 1

noncomputable def View.checked {k g ρ Γ e a o n} (v : View k g ρ Γ e a o n) :
    Fit k g Γ e a n := by
  induction v with
  | direct v fixed q => exact q
  | gen hv old ih => exact .gen hv ih
  | spec u h hv old ih => exact .spec u h hv ih

theorem View.value {k g ρ Γ e a o n} (v : View k g ρ Γ e a o n) :
    Eval (.run e ρ) (.leaf o.value) := by
  induction v with
  | direct v eq d =>
    rw [←eq]
    exact Aperture.Pure.Oracle.valueEval v ρ
  | gen v path ih => exact ih
  | spec w h v path ih => exact ih

def spread : List Data → Env → Env
  | [],ρ => ρ
  | v::vs,ρ => extend v (spread vs ρ)

theorem spread_slot (xs : List Data) (ρ : Env) (j : Nat) :
    spread xs ρ (j+xs.length) = ρ j := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- A typed occurrence proof generated from the authored slot and the
proof of logical environment fit. Bare formula equality proves none of
the exact occurrence/capture fields. -/
structure CaptureRead {k : Nat} {α : Dict Candidate} {Γ : List Ty}
    (ρ : Env) (parent : Born) (i j : Nat) (a b : Ty) where
  callee : Born
  code : E
  cap : Env
  actualParent : parent.value = .clos code cap
  savedPrefix : List Data
  current : ρ = spread savedPrefix cap
  index : Nat
  offset : i = index + savedPrefix.length
  authoredFn : Γ[i]? = some (.arr a b)
  authoredArg : Γ[j]? = some a
  lexical : Capture.Pick parent.captures index callee
  atCapture : cap index = callee.value
  ready : EnvOK k α Γ ρ

theorem CaptureRead.exact {k α Γ ρ parent i j a b}
    (r : CaptureRead (k:=k) (α:=α) (Γ:=Γ) ρ parent i j a b) :
    ρ i = r.callee.value := by
  calc
    ρ i = spread r.savedPrefix r.cap i := congrFun r.current i
    _ = spread r.savedPrefix r.cap (r.index + r.savedPrefix.length) :=
      congrArg (spread r.savedPrefix r.cap) r.offset
    _ = r.cap r.index := spread_slot _ _ _
    _ = r.callee.value := r.atCapture

def CaptureRead.read {k α Γ ρ parent i j a b}
    (r : CaptureRead (k:=k) (α:=α) (Γ:=Γ) ρ parent i j a b) (g : Nat) :
    View k g ρ Γ (.ret i) (.arr a b) r.callee 1 :=
  .direct trivial r.exact (.ret r.authoredFn)

theorem actually_delegated {k α Γ ρ parent i j a b}
    (r : CaptureRead (k:=k) (α:=α) (Γ:=Γ) ρ parent i j a b) :
    r.callee.height < parent.height ∧
      Budget (.invoke r.callee.value (ρ j)) k (M k α b) ∧
      Budget (.run (.call i j) ρ) (k+1) (M k α b) := by
  have h : Budget (.invoke (ρ i) (ρ j)) k (M k α b) :=
    r.ready r.authoredFn _ (r.ready r.authoredArg)
  exact ⟨older_of_lexical_slot r.lexical,r.exact ▸ h,
    h.map (Bill.call (ρ:=ρ) (i:=i) (j:=j)) (fun _ e => e)⟩

/-- No descent condition is needed for passive type transport, since
it introduces no closure activation. At the first actual named call,
the authorized slot separately supplies strict ancestry. -/
theorem type_scope_then_call {k g α Γ ρ parent i j a b}
    (r : CaptureRead (k:=k) (α:=α) (Γ:=Γ) ρ parent i j a b)
    {e a' n} (syntaxView : View k g ρ Γ e a' r.callee n) :
    Eval (.run e ρ) (.leaf r.callee.value) ∧ Budget (.run e ρ) n (M k α a') ∧
    r.callee.height < parent.height ∧
    Budget (.run (.call i j) ρ) (k+1) (M k α b) :=
  ⟨syntaxView.value,syntaxView.checked.sound r.ready,(actually_delegated r).1,
    (actually_delegated r).2.2⟩

namespace Obstruction
abbrev N := Ty.ground
abbrev K := Ty.arr N N
def pBody : E := .bind .zero (.call 1 0)
def qBody : E := .call 2 1
def p (ρ : Env) : Data := .clos pBody ρ
def r (ρ : Env) : Data := .clos (.ret 0) (extend (p ρ) ρ)
def q (ρ : Env) : Data := .clos qBody (extend (r ρ) (extend (p ρ) ρ))

def program : E := .bind (.lam pBody)
  (.bind (.lam (.ret 0)) (.bind (.lam qBody) (.call 2 0)))

def typed : Native.Ask.Check 0 [] program N :=
  .bind (a:=.arr K N) (.lam (.bind .zero (.call (a:=N) rfl rfl)))
    (.bind (a:=K) (.lam (.ret rfl))
      (.bind (a:=K) (.lam (.call (a:=K) rfl rfl)) (.call (a:=K) rfl rfl)))

private theorem bindLeaf {ρ : Env} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k:=fun _ => d) e ?_
  intro y hy
  cases hy
  exact k

theorem p_r (ρ : Env) : Eval (.invoke (p ρ) (r ρ)) (.leaf (.num 0)) :=
  .beta (bindLeaf .zero (.call (.beta .ret)))

theorem q_to_p (ρ : Env) :
    Eval (.run qBody (extend (.num 0) (extend (r ρ) (extend (p ρ) ρ)))) (.leaf (.num 0)) :=
  .call (p_r ρ)

theorem p_to_q (ρ : Env) :
    Eval (.invoke (p ρ) (q ρ)) (.leaf (.num 0)) :=
  .beta (bindLeaf .zero (.call (.beta (q_to_p ρ))))

theorem whole_program (ρ : Env) : Eval (.run program ρ) (.leaf (.num 0)) :=
  bindLeaf (v:=p ρ) .lam (bindLeaf (v:=r ρ) .lam (bindLeaf (v:=q ρ) .lam (.call (p_to_q ρ))))

/-- The exact normalizing path nevertheless uses p→q→p as bare
closures. A function of only the immutable closure cannot certify
these application edges. The next demand p(r) is not the old p(q). -/
theorem no_bare_closure_ranking (ρ : Env) (rank : Data → Nat) :
    ¬ (rank (q ρ) < rank (p ρ) ∧ rank (p ρ) < rank (q ρ)) := by omega

theorem different_actual_demand (ρ : Env) : q ρ ≠ r ρ := by
  intro eq
  obtain ⟨shape,_⟩ := Data.clos.inj eq
  cases shape

end Obstruction

#print axioms older_of_lexical_slot
#print axioms actually_delegated
#print axioms type_scope_then_call
#print axioms Obstruction.whole_program

end Aperture.Tier.GentzenTypedECompositional.Generated
