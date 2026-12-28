import GradedClocks.Internal.ApertureTierPair

/-! Stock source to open program, by recursion on Pf itself.
The checker cannot be bypassed by a residual handler. -/
namespace Aperture.Tier.Source
open Z3Source

set_option maxHeartbeats 3200000 in
def fold (c : Ctx) :
    (p : Pf) → Needs c p → {q : Seq} → infer c p = some q → Proof c q.ant q.suc
  | .id a, _, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases Option.some.inj h
    exact ident _ a
  | .botL, _, _, h => by
    simp only [infer] at h
    cases Option.some.inj h
    exact bottom _
  | .wkL a p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases Option.some.inj h
      exact wkL a (fold c p r hp)
  | .wkR a p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases Option.some.inj h
      exact wkR a (fold c p r hp)
  | .negL p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons a D =>
        cases Option.some.inj h
        exact negL (fold c p r hp)
  | .negR p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons a G =>
        cases Option.some.inj h
        exact negR (fold c p r hp)
  | .andL1 b p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons a G =>
        cases Option.some.inj h
        exact andL1 b (fold c p r hp)
  | .andL2 a p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons b G =>
        cases Option.some.inj h
        exact andL2 a (fold c p r hp)
  | .orR1 b p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons a D =>
        cases Option.some.inj h
        exact orR1 b (fold c p r hp)
  | .orR2 a p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons b D =>
        cases Option.some.inj h
        exact orR2 a (fold c p r hp)
  | .ctrL p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons a T =>
        cases T with
        | nil => contradiction
        | cons b U =>
          simp only at h
          split at h
          case isFalse => contradiction
          rename_i e
          subst b
          cases Option.some.inj h
          exact ctrL (fold c p r hp)
  | .unfocusL n p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons a T =>
        cases y : insertAt? n a T with
        | none => simp [y] at h
        | some U =>
          simp only [y,Option.map] at h
          cases Option.some.inj h
          exact unfocusL n y (fold c p r hp)
  | .ctrR p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons a T =>
        cases T with
        | nil => contradiction
        | cons b U =>
          simp only at h
          split at h
          case isFalse => contradiction
          rename_i e
          subst b
          cases Option.some.inj h
          exact ctrR (fold c p r hp)
  | .unfocusR n p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons a T =>
        cases y : insertAt? n a T with
        | none => simp [y] at h
        | some U =>
          simp only [y,Option.map] at h
          cases Option.some.inj h
          exact unfocusR n y (fold c p r hp)
  | .impR p, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons a G =>
        cases K with
        | nil => contradiction
        | cons b D =>
          cases Option.some.inj h
          exact impR (r.2 b ⟨a,G,D,hp⟩) (fold c p r.1 hp)
  | .cut a p t, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases ht : infer c t with
      | none => simp [ht] at h
      | some qp =>
        obtain ⟨J,I⟩ := qp
        simp only [ht] at h
        cases K with
        | nil => contradiction
        | cons x T =>
          cases J with
          | nil => contradiction
          | cons y U =>
            simp only at h
            split at h
            case isFalse => contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
            cases Option.some.inj h
            exact cut (fold c p r.1 hp) (fold c t r.2 ht)
  | .impL p t, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases ht : infer c t with
      | none => simp [ht] at h
      | some qp =>
        obtain ⟨J,I⟩ := qp
        simp only [ht] at h
        cases K with
        | nil => contradiction
        | cons x T =>
          cases J with
          | nil => contradiction
          | cons y U =>
            simp only at h
            split at h
            case isFalse => contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj h
            exact impL (fold c p r.1 hp) (fold c t r.2 ht)
  | .andR p t, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases ht : infer c t with
      | none => simp [ht] at h
      | some qp =>
        obtain ⟨J,I⟩ := qp
        simp only [ht] at h
        cases K with
        | nil => contradiction
        | cons x T =>
          cases I with
          | nil => contradiction
          | cons y U =>
            simp only at h
            split at h
            case isFalse => contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj h
            exact andR (fold c p r.1 hp) (fold c t r.2 ht)
  | .orL p t, r, _, h => by
    simp only [infer] at h
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases ht : infer c t with
      | none => simp [ht] at h
      | some qp =>
        obtain ⟨J,I⟩ := qp
        simp only [ht] at h
        cases L with
        | nil => contradiction
        | cons x T =>
          cases J with
          | nil => contradiction
          | cons y U =>
            simp only at h
            split at h
            case isFalse => contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj h
            exact orL (fold c p r.1 hp) (fold c t r.2 ht)
  | .allL s a w p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases L with
      | nil => contradiction
      | cons x T =>
        simp only at h
        split at h
        case isFalse => contradiction
        rename_i e
        subst x
        cases Option.some.inj h
        exact r.2 allow T K ⟨p,hp⟩ (fold c p r.1 hp)
  | .exR s a w p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases hp : infer c p with
    | none => simp [hp] at h
    | some qp =>
      obtain ⟨L,K⟩ := qp
      simp only [hp] at h
      cases K with
      | nil => contradiction
      | cons x T =>
        simp only at h
        split at h
        case isFalse => contradiction
        rename_i e
        subst x
        cases Option.some.inj h
        exact r.2 allow L T ⟨p,hp⟩ (fold c p r.1 hp)
  | .allR s a side p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases hp : infer (c.push s) p with
    | none => simp [hp] at h
    | some qp =>
      simp only [hp] at h
      split at h
      case isFalse => contradiction
      rename_i e
      subst qp
      cases Option.some.inj h
      exact r.2 allow (fold (c.push s) p r.1 hp)
  | .exL s a side p, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases hp : infer (c.push s) p with
    | none => simp [hp] at h
    | some qp =>
      simp only [hp] at h
      split at h
      case isFalse => contradiction
      rename_i e
      subst qp
      cases Option.some.inj h
      exact r.2 allow (fold (c.push s) p r.1 hp)
  | .comp s a, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow
  | .ext s, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow
  | .ind a, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow
  | .eqRefl s t, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow
  | .eqSubst s t u a, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow
  | .pa ax, r, _, h => by
    simp only [infer] at h
    split at h
    case isFalse => contradiction
    rename_i allow
    cases Option.some.inj h
    exact r allow

open Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push
variable {n : Nat} {a : Fm}

-- A family of local rules can be supplied once, rather than attaching
-- a certificate to each individual proof. No field quantifies over a
-- checked input to produce an arbitrary open program.
structure Pieces (c : Ctx) where
  head : ∀ b, (∃ a L K, Occurs c (a::L) (b::K)) → Stable c b
  allL : ∀ s b w, UniversalL c s b w
  exR : ∀ s b w, ExistsR c s b w
  allR : ∀ s b side, UniversalR c s b side
  exL : ∀ s b side, ExistsL c s b side
  comp : ∀ s b, Needs c (.comp s b)
  ext : ∀ s, Needs c (.ext s)
  ind : ∀ b, Needs c (.ind b)
  eqRefl : ∀ s t, Needs c (.eqRefl s t)
  eqSubst : ∀ s t u b, Needs c (.eqSubst s t u b)
  pa : ∀ ax, Needs c (.pa ax)

abbrev Kit (n : Nat) := ∀ c : Ctx, c.length = n → Pieces c

def supply (f : Kit n) (c : Ctx) (hc : c.length = n) : (p : Pf) → Needs c p
  | .id _ | .botL => ()
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p => supply f c hc p
  | .cut _ p q | .impL p q | .andR p q | .orL p q =>
    (supply f c hc p,supply f c hc q)
  | .impR p => (supply f c hc p, fun b h => (f c hc).head b (by
      obtain ⟨a,L,K,h⟩ := h; exact ⟨a,L,K,p,h⟩))
  | .allL s b w p => (supply f c hc p,(f c hc).allL s b w)
  | .exR s b w p => (supply f c hc p,(f c hc).exR s b w)
  | .allR s b t p => (supply f (c.push s) ((c.push_length s).trans hc) p,(f c hc).allR s b t)
  | .exL s b t p => (supply f (c.push s) ((c.push_length s).trans hc) p,(f c hc).exL s b t)
  | .comp s b => (f c hc).comp s b
  | .ext s => (f c hc).ext s
  | .ind b => (f c hc).ind b
  | .eqRefl s t => (f c hc).eqRefl s t
  | .eqSubst s t u b => (f c hc).eqSubst s t u b
  | .pa ax => (f c hc).pa ax

def launch (d : Proof (Ctx.empty n) [] [a]) :=
  d.term (dual a +: Frame.start n) .nil (.add 0 rfl .nil)

def launchTyped (d : Proof (Ctx.empty n) [] [a]) :
    Check (n-2) [] (.lam (launch d)) (jt (ty a)) :=
  by
    have h : grade (Ctx.empty n) = n-2 := by simp [grade,Ctx.empty]
    rw [← h]
    exact .lam (d.typed (dual a +: Frame.start n) .nil (.add 0 rfl .nil))

theorem launchSound (d : Proof (Ctx.empty n) [] [a]) (w g R ρ) :
    J g R (pos g R w a) (.clos (launch d) ρ) := by
  intro k hk
  obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Frame.start n) .nil (.add 0 rfl .nil)
    g R w (extend k ρ) (pushReady (readyStart n) _ _) trivial ⟨hk,trivial⟩
  exact ⟨z,.beta hz,valid⟩

end Aperture.Tier.Source
