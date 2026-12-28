import GuardedSequent.Certificate.Readback
/-! Executable sort checking for closed and open target expressions. -/
namespace RichGentzen

def checkKind (p : Prop) [Decidable p] (s : Kind) : Option Kind :=
  if p then some s else none

theorem checkKind_iff {p : Prop} [Decidable p] {s t : Kind} :
    checkKind p s = some t ↔ p ∧ s = t := by
  unfold checkKind; split <;> simp_all

def appKind : Option Kind → Option Kind → Option Kind
  | some (.obj (s+1)), some (.obj j) => checkKind (s = j) .fm
  | _, _ => none

theorem appKind_iff {x y : Option Kind} {t : Kind} :
    appKind x y = some t ↔ ∃ s : Nat, x = some (.obj (s+1)) ∧ y = some (.obj s) ∧ t = .fm := by
  constructor
  · intro h; unfold appKind at h
    split at h
    · rename_i s j
      obtain ⟨rfl,rfl⟩ := checkKind_iff.mp h
      exact ⟨_,rfl,rfl,rfl⟩
    · contradiction
  · rintro ⟨s,rfl,rfl,rfl⟩
    exact checkKind_iff.mpr ⟨rfl,rfl⟩

def E.kind (k : Nat) (Γ : List Nat) : E → Option Kind
  | .slot j => Γ[j]?.bind (fun s => checkKind (s < k) (.obj s))
  | .p s _ => checkKind (s < k) (.obj s)
  | .zero => checkKind (0 < k) (.obj 0)
  | .succ x => checkKind (x.kind k Γ = some (.obj 0)) (.obj 0)
  | .add x y | .mul x y =>
    checkKind (x.kind k Γ = some (.obj 0) ∧ y.kind k Γ = some (.obj 0)) (.obj 0)
  | .abs s a => checkKind (s+1 < k ∧ a.kind k (s::Γ) = some .fm) (.obj (s+1))
  | .bot => some .fm
  | .eq x y => checkKind (x.kind k Γ = some (.obj 0) ∧ y.kind k Γ = some (.obj 0)) .fm
  | .ap x y => appKind (x.kind k Γ) (y.kind k Γ)
  | .neg a => checkKind (a.kind k Γ = some .fm) .fm
  | .conj a b => checkKind (a.kind k Γ = some .fm ∧ b.kind k Γ = some .fm) .fm
  | .all s a => checkKind (s < k ∧ a.kind k (s::Γ) = some .fm) .fm

variable {k : Nat} {Γ : List Nat} {x : E} {t : Kind}

theorem OK.check (h : OK k Γ x t) : x.kind k Γ = some t := by
  induction h with
  | slot a b => simp [E.kind,a,checkKind,b]
  | p a | zero a => exact checkKind_iff.mpr ⟨a,rfl⟩
  | succ _ ih | neg _ ih => exact checkKind_iff.mpr ⟨ih,rfl⟩
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | conj _ _ ih jh =>
    exact checkKind_iff.mpr ⟨⟨ih,jh⟩,rfl⟩
  | abs h _ ih | all h _ ih => exact checkKind_iff.mpr ⟨⟨h,ih⟩,rfl⟩
  | bot => rfl
  | ap _ _ ih jh => exact appKind_iff.mpr ⟨_,ih,jh,rfl⟩

theorem OK.ofCheck (h : x.kind k Γ = some t) : OK k Γ x t := by
  induction x generalizing Γ t with
  | slot j =>
    rw [E.kind, Option.bind_eq_some_iff] at h
    obtain ⟨s,q,r⟩ := h
    obtain ⟨a,rfl⟩ := checkKind_iff.mp r
    exact .slot q a
  | p s j => rw [E.kind,checkKind_iff] at h; obtain ⟨a,rfl⟩ := h; exact .p a
  | zero => rw [E.kind,checkKind_iff] at h; obtain ⟨a,rfl⟩ := h; exact .zero a
  | succ x ih =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨a,rfl⟩ := h; exact .succ (ih a)
  | add x y ih jh =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .add (ih a) (jh b)
  | mul x y ih jh =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .mul (ih a) (jh b)
  | abs s x ih =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .abs a (ih b)
  | bot => rw [E.kind] at h; cases h; exact .bot
  | eq x y ih jh =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .eq (ih a) (jh b)
  | ap x y ih jh =>
    rw [E.kind,appKind_iff] at h; obtain ⟨_,a,b,rfl⟩ := h; exact .ap (ih a) (jh b)
  | neg x ih =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨a,rfl⟩ := h; exact .neg (ih a)
  | conj x y ih jh =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .conj (ih a) (jh b)
  | all s x ih =>
    rw [E.kind,checkKind_iff] at h; obtain ⟨⟨a,b⟩,rfl⟩ := h; exact .all a (ih b)

theorem kind_iff : x.kind k Γ = some t ↔ OK k Γ x t := ⟨OK.ofCheck, OK.check⟩

def well (k : Nat) (C : Br) := C.all (fun m => match m with
  | .pos a | .neg a => decide (a.kind k [] = some .fm))

theorem well_iff {C : Br} : well k C = true ↔ typed k C := by
  rw [well,List.all_eq_true]
  exact forall_congr' (fun m => forall_congr' (fun _ => by
    cases m <;> simp [kind_iff]))

end RichGentzen
