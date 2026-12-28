import GradedClocks.Internal.ApertureOpenNeeds

/-! Stock source to open program, by recursion on Pf itself.
The checker cannot be bypassed by a residual handler. -/
namespace Aperture.Bridge.OpenLK
open Z3Source

set_option maxHeartbeats 3200000 in
def fold (M : Ctx → Language) (c : Ctx) :
    (p : Pf) → Needs M c p → {q : Seq} → infer c p = some q → Proof (M c) q.ant q.suc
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
      exact wkL a (fold M c p r hp)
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
      exact wkR a (fold M c p r hp)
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
        exact negL (fold M c p r hp)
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
        exact negR (fold M c p r hp)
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
        exact andL1 b (fold M c p r hp)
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
        exact andL2 a (fold M c p r hp)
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
        exact orR1 b (fold M c p r hp)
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
        exact orR2 a (fold M c p r hp)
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
          exact ctrL (fold M c p r hp)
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
          exact unfocusL n y (fold M c p r hp)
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
          exact ctrR (fold M c p r hp)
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
          exact unfocusR n y (fold M c p r hp)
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
          exact impR (stabilize _ b (r.2 b ⟨a,G,D,hp⟩)) (fold M c p r.1 hp)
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
            exact cut (fold M c p r.1 hp) (fold M c t r.2 ht)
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
            exact impL (fold M c p r.1 hp) (fold M c t r.2 ht)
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
            exact andR (fold M c p r.1 hp) (fold M c t r.2 ht)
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
            exact orL (fold M c p r.1 hp) (fold M c t r.2 ht)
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
        exact r.2 allow T K ⟨p,hp⟩ (fold M c p r.1 hp)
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
        exact r.2 allow L T ⟨p,hp⟩ (fold M c p r.1 hp)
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
      exact r.2 allow (fold M (c.push s) p r.1 hp)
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
      exact r.2 allow (fold M (c.push s) p r.1 hp)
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

end Aperture.Bridge.OpenLK
