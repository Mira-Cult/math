import OrderPotentialTypes

set_option autoImplicit false
namespace NativeLongAsk
namespace OrderFormation
open OrderPotential

def allowed (g : Nat) (k : Kind) : Bool :=
  (List.range (g+1)).any (fun n => k == levelKind n)

theorem allowedExact (g : Nat) (k : Kind) :
    allowed g k = true ↔ AllowedKind g k := by
  simp [allowed, AllowedKind, Nat.lt_succ_iff]

def infer (g : Nat) (Δ : List Kind) : Ty → Option Kind
  | .var i => (Δ[i]?).filter (allowed g)
  | .arr a b =>
    if infer g Δ a == some .star && infer g Δ b == some .star then some .star else none
  | .all k b =>
    if allowed g k && infer g (k::Δ) b == some .star then some .star else none
  | .lam k b => do
    let l ← infer g (k::Δ) b
    let out := Kind.arr k l
    if allowed g out then some out else none
  | .app f a => do
    let fk ← infer g Δ f
    match fk with
    | .star => none
    | .arr k l => if infer g Δ a == some k then some l else none

theorem inferSound {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : infer g Δ t = some k) : Graded g Δ t k := by
  induction t generalizing Δ k with
  | var i =>
    simp [infer] at h
    exact .var h.1 ((allowedExact _ _).mp h.2)
  | arr a b ia ib =>
    simp only [infer] at h
    split at h
    next ok =>
      simp at h ok
      subst k
      exact .arr (ia ok.1) (ib ok.2)
    next => contradiction
  | all l b ih =>
    simp only [infer] at h
    split at h
    next ok =>
      simp at h ok
      subst k
      exact .all ((allowedExact _ _).mp ok.1) (ih ok.2)
    next => contradiction
  | lam l b ih =>
    cases eb : infer g (l::Δ) b with
    | none => simp [infer, eb] at h
    | some m =>
      rw [infer, eb] at h
      change (if allowed g (.arr l m) then some (.arr l m) else none) = some k at h
      split at h
      next ok =>
        cases h
        exact .lam ((allowedExact _ _).mp ok) (ih eb)
      next => contradiction
  | app f a iff ia =>
    cases ef : infer g Δ f with
    | none => simp [infer, ef] at h
    | some fk =>
      cases fk with
      | star => simp [infer, ef] at h
      | arr l m =>
        rw [infer, ef] at h
        change (if infer g Δ a == some l then some m else none) = some k at h
        split at h
        next ok =>
          simp at h ok
          subst k
          exact .app (iff ef) (ia ok)
        next => contradiction

theorem inferComplete {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : infer g Δ t = some k := by
  induction h with
  | var h a => simp [infer, h, (allowedExact _ _).mpr a]
  | arr _ _ ia ib => simp [infer, ia, ib]
  | all a _ ih => simp [infer, ih, (allowedExact _ _).mpr a]
  | lam a _ ih => simp [infer, ih, (allowedExact _ _).mpr a]
  | app _ _ iff ia => simp [infer, iff, ia]

theorem inferExact {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} :
    infer g Δ t = some k ↔ Graded g Δ t k :=
  ⟨inferSound, inferComplete⟩

/-- Finite type syntax pool. Recursive stages include all prior
subexpression types, and variable/kind bounds are explicit. -/
def types (g b : Nat) : Nat → List Ty
  | 0 => (List.range (b+1)).map Ty.var
  | n+1 =>
    let p := types g b n
    let ks := (List.range (g+1)).map levelKind
    p ++ (p.flatMap fun a => p.map fun z => .arr a z) ++
      (ks.flatMap fun k => p.map fun z => .all k z) ++
      (ks.flatMap fun k => p.map fun z => .lam k z) ++
      (p.flatMap fun a => p.map fun z => .app a z)

theorem types_nested (g b n : Nat) {t : Ty} (h : t ∈ types g b n) :
    t ∈ types g b (n+1) := by simp [types, h]

theorem types_depth_mono (g b : Nat) {n m : Nat} (h : n ≤ m) {t : Ty}
    (ht : t ∈ types g b n) : t ∈ types g b m := by
  induction h with
  | refl => exact ht
  | step _ ih => exact types_nested g b _ ih

theorem types_bound_mono (g : Nat) {b c : Nat} (h : b ≤ c) (n : Nat)
    {t : Ty} (ht : t ∈ types g b n) : t ∈ types g c n := by
  induction n generalizing t with
  | zero =>
    simp [types] at ht ⊢
    obtain ⟨i, hi, rfl⟩ := ht
    exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_succ h), rfl⟩
  | succ n ih =>
    simp only [types, List.mem_append, List.mem_flatMap, List.mem_map] at ht ⊢
    rcases ht with (((h₀|⟨a,ha,z,hz,rfl⟩)|⟨k,⟨m,hm,rfl⟩,z,hz,rfl⟩)|⟨k,⟨m,hm,rfl⟩,z,hz,rfl⟩)|⟨a,ha,z,hz,rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (ih h₀))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a,ih ha,z,ih hz,rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_,⟨m,hm,rfl⟩,z,ih hz,rfl⟩))
    · exact Or.inl (Or.inr ⟨_,⟨m,hm,rfl⟩,z,ih hz,rfl⟩)
    · exact Or.inr ⟨a,ih ha,z,ih hz,rfl⟩

theorem types_covers {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : ∃ b n, t ∈ types g b n := by
  induction h with
  | @var Δ i k h a => exact ⟨i,0,by simp [types]⟩
  | arr _ _ ia ib =>
    obtain ⟨b,n,ha⟩ := ia
    obtain ⟨c,m,hb⟩ := ib
    let B := max b c
    let N := max n m
    have ha' := types_depth_mono g B (Nat.le_max_left n m) (types_bound_mono g (Nat.le_max_left b c) n ha)
    have hb' := types_depth_mono g B (Nat.le_max_right n m) (types_bound_mono g (Nat.le_max_right b c) m hb)
    refine ⟨B,N+1,?_⟩
    simp only [types, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_,ha',_,hb',rfl⟩)))
  | all a _ ih =>
    obtain ⟨b,n,hb⟩ := ih
    obtain ⟨m,hm,rfl⟩ := a
    refine ⟨b,n+1,?_⟩
    simp only [types, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨_,⟨m,List.mem_range.mpr (Nat.lt_succ_of_le hm),rfl⟩,_,hb,rfl⟩))
  | lam a _ ih =>
    obtain ⟨b,n,hb⟩ := ih
    obtain ⟨m,hm,rfl⟩ := (allowedChildren a).1
    refine ⟨b,n+1,?_⟩
    simp only [types, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨_,⟨m,List.mem_range.mpr (Nat.lt_succ_of_le hm),rfl⟩,_,hb,rfl⟩)
  | app _ _ iff ia =>
    obtain ⟨b,n,hf⟩ := iff
    obtain ⟨c,m,ha⟩ := ia
    let B := max b c
    let N := max n m
    have hf' := types_depth_mono g B (Nat.le_max_left n m) (types_bound_mono g (Nat.le_max_left b c) n hf)
    have ha' := types_depth_mono g B (Nat.le_max_right n m) (types_bound_mono g (Nat.le_max_right b c) m ha)
    refine ⟨B,N+1,?_⟩
    simp only [types, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨_,hf',_,ha',rfl⟩

/-- Immediate type-beta reductions, structurally generated. This
avoids relying on an unverified type normalizer in stage synthesis. -/
def headRed (f a : Ty) : List Ty :=
  match f with
  | .lam _k b => [b.plug a]
  | _ => []

def reductions : Ty → List Ty
  | .var _ => []
  | .arr a b => (reductions a |>.map (fun a' => .arr a' b)) ++
      (reductions b |>.map (Ty.arr a))
  | .all k b => (reductions b).map (Ty.all k)
  | .lam k b => (reductions b).map (Ty.lam k)
  | .app f a => headRed f a ++
    (reductions f |>.map (fun f' => .app f' a)) ++
    (reductions a |>.map (Ty.app f))

theorem headRedSound {f a b : Ty} (h : b ∈ headRed f a) : TyStep (.app f a) b := by
  cases f <;> simp [headRed] at h
  subst b
  exact .beta _ _ _

theorem reductionsSound {a b : Ty} (h : b ∈ reductions a) : TyStep a b := by
  induction a generalizing b with
  | var => simp [reductions] at h
  | arr a z ia iz =>
    simp only [reductions, List.mem_append, List.mem_map] at h
    rcases h with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
    · exact .arrL (ia hc)
    · exact .arrR (iz hc)
  | all k a ih =>
    simp only [reductions, List.mem_map] at h
    obtain ⟨c,hc,rfl⟩ := h
    exact .all (ih hc)
  | lam k a ih =>
    simp only [reductions, List.mem_map] at h
    obtain ⟨c,hc,rfl⟩ := h
    exact .lam (ih hc)
  | app f a iff ia =>
    simp only [reductions, List.mem_append, List.mem_map] at h
    rcases h with (h|⟨c,hc,rfl⟩)|⟨c,hc,rfl⟩
    · exact headRedSound h
    · exact .appL (iff hc)
    · exact .appR (ia hc)

theorem reductionsComplete {a b : Ty} (h : TyStep a b) : b ∈ reductions a := by
  induction h with
  | beta k b a => simp [reductions, headRed]
  | arrL h ih => simp [reductions, ih]
  | arrR h ih => simp [reductions, ih]
  | all h ih => simp [reductions, ih]
  | lam h ih => simp [reductions, ih]
  | appL h ih => simp [reductions, ih]
  | appR h ih => simp [reductions, ih]

theorem reductionsExact {a b : Ty} : b ∈ reductions a ↔ TyStep a b :=
  ⟨reductionsSound, reductionsComplete⟩

structure Signature where
  kinds : List Kind
  context : List Ty
  result : Ty
  deriving DecidableEq, Repr

def signatureOK (g : Nat) (s : Signature) : Bool :=
  s.kinds.all (allowed g) &&
    s.context.all (fun t => infer g s.kinds t == some .star) &&
    (infer g s.kinds s.result == some .star)

theorem signatureResult {g : Nat} {s : Signature} (h : signatureOK g s = true) :
    Graded g s.kinds s.result .star := by
  simp [signatureOK] at h
  exact inferSound h.2

/-- Formation alternatives, not source term codes. The few constants
are the nominated term variables of the fixed primitive context; no
Ask constructor is present. Conversions use one actual type-beta edge
in either direction or literal equality. -/
inductive Shape where
  | var (i : Nat)
  | lam (a b : Ty)
  | app (a : Ty)
  | gen (k : Kind) (b : Ty)
  | spec (k : Kind) (b a : Ty)
  | conv (a : Ty)
  deriving DecidableEq, Repr

def premises (s : Signature) : Shape → List Signature
  | .var _ => []
  | .lam a b => [⟨s.kinds,a::s.context,b⟩]
  | .app a => [⟨s.kinds,s.context,.arr a s.result⟩,⟨s.kinds,s.context,a⟩]
  | .gen k b => [⟨k::s.kinds,s.context.map (fun a=>a.ren (·+1)),b⟩]
  | .spec k b _ => [⟨s.kinds,s.context,.all k b⟩]
  | .conv a => [⟨s.kinds,s.context,a⟩]

def localCheck (g : Nat) (s : Signature) : Shape → Bool
  | .var i => s.context[i]? == some s.result
  | .lam a b => s.result == .arr a b && infer g s.kinds a == some .star
  | .app a => infer g s.kinds a == some .star
  | .gen k b => s.result == .all k b
  | .spec k b a => s.result == b.plug a && infer g s.kinds a == some k
  | .conv a => a == s.result || (reductions a).contains s.result || (reductions s.result).contains a

def ruleCheck (g : Nat) (s : Signature) (r : Shape) : Bool :=
  signatureOK g s && (premises s r).all (signatureOK g) && localCheck g s r

def Rule (g : Nat) (s : Signature) := {r : Shape // ruleCheck g s r = true}

def rawAlternatives (g b : Nat) (s : Signature) : List Shape :=
  let p := types g b b
  let ks := (List.range (g+1)).map levelKind
  (List.range s.context.length).map Shape.var ++
  (match s.result with | .arr a c => [.lam a c] | _ => []) ++
  p.map Shape.app ++
  (match s.result with | .all k c => [.gen k c] | _ => []) ++
  (ks.flatMap fun k=>p.flatMap fun c=>p.map fun a=>.spec k c a) ++
  p.map Shape.conv

def fits (g b : Nat) (s : Signature) : Bool :=
  signatureOK g s && s.context.length ≤ b && s.kinds.length ≤ b &&
    s.context.all (fun a => (types g b b).contains a) &&
    (types g b b).contains s.result

def alternatives (g b : Nat) (s : Signature) : List (Rule g s) :=
  if fits g b s then
    (rawAlternatives g b s).filterMap fun r =>
      if h : ruleCheck g s r = true then some ⟨r,h⟩ else none
  else []

/-- Rebuild actual pure term syntax. Primitive operator meanings can
be bound to the designated variables of the fixed root context. -/
def assemble (s : Signature) (r : Shape) : ((i : Fin (premises s r).length) → Term) → Term :=
  match r with
  | .var i => fun _=>.var i
  | .lam a _ => fun p=>.lam a (p ⟨0,by simp [premises]⟩)
  | .app _ => fun p=>.app (p ⟨0,by simp [premises]⟩) (p ⟨1,by simp [premises]⟩)
  | .gen k _ => fun p=>.gen k (p ⟨0,by simp [premises]⟩)
  | .spec _ _ a => fun p=>.spec (p ⟨0,by simp [premises]⟩) a
  | .conv _ => fun p=>p ⟨0,by simp [premises]⟩

inductive Pure : Term → Prop where
  | var (i : Nat) : Pure (.var i)
  | lam {a : Ty} {b : Term} : Pure b → Pure (.lam a b)
  | app {f a : Term} : Pure f → Pure a → Pure (.app f a)
  | gen {k : Kind} {b : Term} : Pure b → Pure (.gen k b)
  | spec {f : Term} {a : Ty} : Pure f → Pure (.spec f a)

theorem assemblePure (s : Signature) (r : Shape)
    (p : (i : Fin (premises s r).length) → Term)
    (h : ∀ i, Pure (p i)) : Pure (assemble s r p) := by
  cases r with
  | var => exact .var _
  | lam => exact .lam (h ⟨0,by simp [premises]⟩)
  | app => exact .app (h ⟨0,by simp [premises]⟩) (h ⟨1,by simp [premises]⟩)
  | gen => exact .gen (h ⟨0,by simp [premises]⟩)
  | spec => exact .spec (h ⟨0,by simp [premises]⟩)
  | conv => exact h ⟨0,by simp [premises]⟩

theorem assembleTyped {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length) → Term)
    (h : ∀ i, Typed ((premises s r.val).get i).kinds
      ((premises s r.val).get i).context (p i) ((premises s r.val).get i).result) :
    Typed s.kinds s.context (assemble s r.val p) s.result := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s = true := by simp [ruleCheck] at hr; exact hr.1.1
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    exact .var (by simpa [localCheck] using hlocal)
  | lam a b =>
    simp [localCheck] at hlocal
    rw [hlocal.1]
    exact .lam (inferSound hlocal.2).kinded (h ⟨0,by simp [premises]⟩)
  | app a =>
    exact .app (h ⟨0,by simp [premises]⟩) (h ⟨1,by simp [premises]⟩)
  | gen k b =>
    simp [localCheck] at hlocal
    rw [hlocal]
    exact .gen (h ⟨0,by simp [premises]⟩)
  | spec k b a =>
    simp [localCheck] at hlocal
    rw [hlocal.1]
    exact .spec (h ⟨0,by simp [premises]⟩) (inferSound hlocal.2).kinded
  | conv a =>
    simp [localCheck, reductionsExact] at hlocal
    have e : TyEq a s.result := by
      rcases hlocal with (eq | fwd) | rev
      · subst a; exact .refl _
      · exact .edge fwd
      · exact .symm (.edge rev)
    exact .conv (h ⟨0,by simp [premises]⟩) e (signatureResult hs).kinded

theorem poolMono (g : Nat) {b c : Nat} (h : b ≤ c) {t : Ty}
    (ht : t ∈ types g b b) : t ∈ types g c c :=
  types_depth_mono g c h (types_bound_mono g h b ht)

theorem poolCovers {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} (h : Graded g Δ t k) :
    ∃ b, t ∈ types g b b := by
  obtain ⟨b,n,h⟩ := types_covers h
  exact ⟨max b n,types_depth_mono g (max b n) (Nat.le_max_right _ _)
    (types_bound_mono g (Nat.le_max_left _ _) n h)⟩

theorem poolListCovers (g : Nat) (xs : List Ty)
    (h : ∀ a ∈ xs, ∃ b, a ∈ types g b b) :
    ∃ b, ∀ a ∈ xs, a ∈ types g b b := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := h x (by simp)
    obtain ⟨c,hc⟩ := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    refine ⟨max b c,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact poolMono g (Nat.le_max_left _ _) hb
    · exact poolMono g (Nat.le_max_right _ _) (hc a ha)

theorem fitsMono {g b c : Nat} {s : Signature}
    (h : b ≤ c) (hs : fits g b s = true) : fits g c s = true := by
  simp [fits] at hs ⊢
  rcases hs with ⟨⟨⟨⟨ok,ctx⟩,ks⟩,mem⟩,res⟩
  exact ⟨⟨⟨⟨ok,Nat.le_trans ctx h⟩,Nat.le_trans ks h⟩,fun a ha=>poolMono g h (mem a ha)⟩,
    poolMono g h res⟩

theorem signatureFits {g : Nat} {s : Signature}
    (h : signatureOK g s = true) : ∃ b, fits g b s = true := by
  have ctx : ∀ a ∈ s.context, Graded g s.kinds a .star := by
    simp [signatureOK] at h
    intro a ha
    exact inferSound (h.1.2 a ha)
  obtain ⟨b,hb⟩ := poolListCovers g s.context (fun a ha=>poolCovers (ctx a ha))
  obtain ⟨c,hc⟩ := poolCovers (signatureResult h)
  let B := max (max b c) (max s.context.length s.kinds.length)
  refine ⟨B,?_⟩
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨⟨⟨⟨h,Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩,
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩,
    fun a ha=>poolMono g (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (hb a ha)⟩,
    poolMono g (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hc⟩

theorem rawMono {g b c : Nat} {s : Signature} {r : Shape}
    (h : b ≤ c) (hr : r ∈ rawAlternatives g b s) : r ∈ rawAlternatives g c s := by
  simp only [rawAlternatives, List.mem_append, List.mem_flatMap, List.mem_map] at hr ⊢
  rcases hr with ((((h₀|h₁)|⟨a,ha,rfl⟩)|h₃)|⟨k,hk,t,ht,a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h₀))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h₁))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a,poolMono g h ha,rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr h₃))
  · exact Or.inl (Or.inr ⟨k,hk,t,poolMono g h ht,a,poolMono g h ha,rfl⟩)
  · exact Or.inr ⟨a,poolMono g h ha,rfl⟩

theorem alternativesExact {g b : Nat} {s : Signature} (r : Rule g s) :
    r ∈ alternatives g b s ↔ fits g b s = true ∧ r.val ∈ rawAlternatives g b s := by
  unfold alternatives
  split
  next h =>
    simp only [h, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨a,ha,e⟩
      split at e
      · have eq : a = r.val := congrArg Subtype.val (Option.some.inj e)
        exact eq ▸ ha
      · contradiction
    · intro hr
      refine ⟨r.val,hr,?_⟩
      rw [dite_eq_left r.property]
      exact congrArg some (Subtype.ext rfl)
  next h => simp [h]

theorem alternativesMono {g b c : Nat} {s : Signature} {r : Rule g s}
    (h : b ≤ c) (hr : r ∈ alternatives g b s) : r ∈ alternatives g c s :=
  (alternativesExact r).mpr
    ⟨fitsMono h ((alternativesExact r).mp hr).1,rawMono h ((alternativesExact r).mp hr).2⟩

theorem rawCovers {g : Nat} {s : Signature} (r : Rule g s) :
    ∃ b, r.val ∈ rawAlternatives g b s := by
  obtain ⟨r,h⟩ := r
  have hl : localCheck g s r = true := by simp [ruleCheck] at h; exact h.2
  have hp : ∀ x ∈ premises s r, signatureOK g x = true := by
    simp [ruleCheck] at h
    exact h.1.2
  cases r with
  | var i =>
    have h : s.context[i]? = some s.result := by simpa [localCheck] using hl
    have hi : i < s.context.length := (List.getElem?_eq_some_iff.mp h).choose
    refine ⟨0,?_⟩
    simp [rawAlternatives, hi]
  | lam a b =>
    simp [localCheck] at hl
    refine ⟨0,?_⟩
    simp [rawAlternatives, hl.1]
  | app a =>
    have ha : Graded g s.kinds a .star := inferSound (by simpa [localCheck] using hl)
    obtain ⟨b,hb⟩ := poolCovers ha
    exact ⟨b,by simp [rawAlternatives, hb]⟩
  | gen k b =>
    simp [localCheck] at hl
    exact ⟨0,by simp [rawAlternatives, hl]⟩
  | spec k b a =>
    simp [localCheck] at hl
    have ha := inferSound hl.2
    obtain ⟨c,hc⟩ := poolCovers ha
    have hk := ha.allowed
    obtain ⟨m,hm,rfl⟩ := hk
    have hb : Graded g ((levelKind m)::s.kinds) b .star := by
      have hf : Graded g s.kinds (.all (levelKind m) b) .star :=
        signatureResult (hp ⟨s.kinds,s.context,.all (levelKind m) b⟩ (by simp [premises]))
      cases hf with
      | all _ h => exact h
    obtain ⟨d,hd⟩ := poolCovers hb
    refine ⟨max c d,?_⟩
    simp only [rawAlternatives, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨_,⟨m,List.mem_range.mpr (Nat.lt_succ_of_le hm),rfl⟩,
      b,poolMono g (Nat.le_max_right _ _) hd,a,poolMono g (Nat.le_max_left _ _) hc,rfl⟩)
  | conv a =>
    have ha : Graded g s.kinds a .star := signatureResult (hp ⟨s.kinds,s.context,a⟩ (by simp [premises]))
    obtain ⟨b,hb⟩ := poolCovers ha
    exact ⟨b,by simp [rawAlternatives, hb]⟩

theorem alternativesCover {g : Nat} {s : Signature} (r : Rule g s) :
    ∃ b, r ∈ alternatives g b s := by
  have ok : signatureOK g s = true := by
    have h := r.property
    simp [ruleCheck] at h
    exact h.1.1
  obtain ⟨b,hb⟩ := signatureFits ok
  obtain ⟨c,hc⟩ := rawCovers r
  exact ⟨max b c,(alternativesExact r).mpr
    ⟨fitsMono (Nat.le_max_left _ _) hb,rawMono (Nat.le_max_right _ _) hc⟩⟩

#print axioms alternativesCover
#print axioms alternativesMono
#print axioms reductionsExact
#print axioms assembleTyped
#print axioms inferExact
#print axioms types_covers
end OrderFormation
end NativeLongAsk
