import FiniteOrderCollapsing.Structural.SourceGradeExact
namespace FiniteTrace.OperatorCertificate
open Aperture.Tier Aperture.Tier.Native
open Aperture.Pure (S ValueForm)

/-- Independent finite typing syntax. It contains no Stock proof predicate
and no execution-history order. Only ordinary finite-kind term typing. -/
inductive Cert where
  | var (i : Nat)
  | lam (a : Ty) (b : Cert)
  | app (f x : Cert)
  | draw
  | gen (j : Nat) (b : Cert)
  | spec (j : Nat) (x : Ty) (b : Cert)
  deriving Repr, DecidableEq

def source : Cert → S
  | .var i => .var i
  | .lam _ b => .lam (source b)
  | .app f x => .app (source f) (source x)
  | .draw => .draw
  | .gen _ b | .spec _ _ b => source b

def actualGrade : Cert → Nat
  | .var _ | .draw => 0
  | .lam _ b | .gen _ b => actualGrade b
  | .app f x => max (actualGrade f) (actualGrade x)
  | .spec j _ b => max j (actualGrade b)

/-- Weighted finite size: all numeric fields are charged so every bounded
stage contains finitely many certificates, not an unbounded numeral code. -/
def tySize : Ty → Nat
  | .ground => 1
  | .var i => i+1
  | .arr a b => tySize a + tySize b + 1
  | .all j b => j + tySize b + 1
  | .app j f u => j + f + tySize u + 1

def costSize : Cert → Nat
  | .var i => i+1
  | .lam a b => tySize a + costSize b + 1
  | .app f x => costSize f + costSize x + 1
  | .draw => 1
  | .gen j b => j + costSize b + 1
  | .spec j x b => j + tySize x + costSize b + 1

def valueForm : S → Bool
  | .var _ | .lam _ => true
  | _ => false
theorem valueFormIff (m : S) : valueForm m = true ↔ ValueForm m := by
  cases m <;> simp [valueForm,ValueForm]

/-- A total recursive type checker for the independent syntax. Hereditary
type substitution is the original grade-recursive function. -/
def infer (g : Nat) (Γ : List Ty) : Cert → Option Ty
  | .var i => Γ[i]?
  | .lam a b => (infer g (a::Γ) b).map (.arr a)
  | .app f x => do
    let a ← infer g Γ f
    let b ← infer g Γ x
    match a with
    | .arr p q => if p = b then some q else none
    | _ => none
  | .draw => some N
  | .gen j b =>
    if valueForm (source b) then (infer g (Γ.map (rename (bump j))) b).map (.all j)
    else none
  | .spec j x b => do
    let a ← infer g Γ b
    match a with
    | .all k body => if k = j ∧ j ≤ g then some (inst j 0 x body) else none
    | _ => none

theorem sound (c : Cert) {g Γ a} (h : infer g Γ c = some a) :
    Nonempty (CBV g Γ (source c) a) := by
  induction c generalizing Γ a with
  | var i => exact ⟨.var h⟩
  | lam t b ih =>
    simp only [infer] at h
    cases e : infer g (t::Γ) b with
    | none => simp [e] at h
    | some q =>
      simp [e] at h
      subst a
      obtain ⟨r⟩ := ih e
      exact ⟨.lam r⟩
  | app f x ihf ihx =>
    simp only [infer] at h
    cases ef : infer g Γ f with
    | none => simp [ef] at h
    | some tf =>
      cases ex : infer g Γ x with
      | none => simp [ef,ex] at h
      | some tx =>
        cases tf <;> simp [ef,ex] at h
        rename_i p q
        obtain ⟨e,rfl⟩ := h
        subst p
        obtain ⟨df⟩ := ihf ef
        obtain ⟨dx⟩ := ihx ex
        exact ⟨.app df dx⟩
  | draw =>
    simp [infer] at h
    subst a
    exact ⟨.draw⟩
  | gen j b ih =>
    simp only [infer] at h
    split at h
    · rename_i v
      cases e : infer g (Γ.map (rename (bump j))) b with
      | none => simp [e] at h
      | some q =>
        simp [e] at h
        subst a
        obtain ⟨r⟩ := ih e
        exact ⟨.gen ((valueFormIff _).mp v) r⟩
    · contradiction
  | spec j x b ih =>
    simp only [infer] at h
    cases e : infer g Γ b with
    | none => simp [e] at h
    | some q =>
      cases q <;> simp [e] at h
      rename_i k body
      obtain ⟨⟨e',jg⟩,ha⟩ := h
      subst k
      subst a
      obtain ⟨r⟩ := ih e
      exact ⟨.spec x jg r⟩

/-- The actual existing typed reader has a direct independent certificate,
with no search through source proof codes. -/
def extract {g Γ m a} (d : CBV g Γ m a) : Cert :=
  match d with
  | @CBV.var _ _ i _ _ => .var i
  | @CBV.lam _ _ _ a _ d => .lam a (extract d)
  | .app f x => .app (extract f) (extract x)
  | .draw => .draw
  | .gen (j := j) _ d => .gen j (extract d)
  | .spec (j := j) x _ d => .spec j x (extract d)

theorem extractSource {g Γ m a} (d : CBV g Γ m a) : source (extract d) = m := by
  induction d <;> simp_all [extract,source]

theorem extractGrade {g Γ m a} (d : CBV g Γ m a) :
    actualGrade (extract d) = FiniteTrace.SourceGradeExact.req d := by
  induction d <;> simp_all [extract,actualGrade,FiniteTrace.SourceGradeExact.req]

theorem extractInfer {g Γ m a} (d : CBV g Γ m a) :
    infer g Γ (extract d) = some a := by
  induction d with
  | var e => exact e
  | lam _ ih => simp [extract,infer,ih]
  | app _ _ ihf ihx => simp [extract,infer,ihf,ihx]
  | draw => rfl
  | gen v d ih =>
    simp only [extract,infer,extractSource d,(valueFormIff _).mpr v,ite_true,ih,Option.map_some]
  | spec x jg d ih => simp [extract,infer,ih,jg]

def admitted (g d : Nat) (e : Cert) : Bool :=
  decide (costSize e ≤ d ∧ actualGrade e ≤ g) && (infer g [] e).isSome

theorem reqLe {g Γ m a} (d : CBV g Γ m a) : actualGrade (extract d) ≤ g := by
  induction d <;> simp_all [extract,actualGrade] <;> omega

theorem admittedExtract {g m a} (d : CBV g [] m a) :
    admitted g (costSize (extract d)) (extract d) = true := by
  simp [admitted,reqLe d,extractInfer]

theorem gradeStable (c : Cert) (g h : Nat) {Γ : List Ty}
    (hg : actualGrade c ≤ g) (hh : actualGrade c ≤ h) :
    infer g Γ c = infer h Γ c := by
  induction c generalizing Γ with
  | var | draw => rfl
  | lam a b ih => simpa [infer] using congrArg (Option.map (Ty.arr a)) (ih hg hh)
  | app f x ihf ihx =>
    simp only [actualGrade] at hg hh
    simp only [infer,ihf (Nat.max_le.mp hg).1 (Nat.max_le.mp hh).1,
      ihx (Nat.max_le.mp hg).2 (Nat.max_le.mp hh).2]
  | gen j b ih =>
    simp only [infer,ih hg hh]
  | spec j x b ih =>
    simp only [actualGrade] at hg hh
    have eg := (Nat.max_le.mp hg)
    have eh := (Nat.max_le.mp hh)
    simp only [infer,ih eg.2 eh.2]
    simp [eg.1,eh.1]

theorem admittedLater {g h d d' : Nat} {e : Cert} (hmem : admitted g d e = true)
    (gg : g≤h) (dd : d≤d') : admitted h d' e = true := by
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq] at hmem ⊢
  have e' := gradeStable e g h (Γ := []) hmem.1.2 (Nat.le_trans hmem.1.2 gg)
  exact ⟨⟨Nat.le_trans hmem.1.1 dd,Nat.le_trans hmem.1.2 gg⟩,e' ▸ hmem.2⟩

def tyTokens : Ty → List Nat
  | .ground => [0]
  | .var i => [1,i]
  | .arr a b => [2] ++ tyTokens a ++ tyTokens b
  | .all j b => [3,j] ++ tyTokens b
  | .app j f w => [4,j,f] ++ tyTokens w

def tokens : Cert → List Nat
  | .var i => [0,i]
  | .lam a b => [1] ++ tyTokens a ++ tokens b
  | .app f x => [2] ++ tokens f ++ tokens x
  | .draw => [3]
  | .gen j b => [4,j] ++ tokens b
  | .spec j x b => [5,j] ++ tyTokens x ++ tokens b

def parseTy : Nat → List Nat → Option (Ty × List Nat)
  | 0,_ => none
  | fuel+1,ls =>
    match ls with
    | 0::rest => some (.ground,rest)
    | 1::i::rest => some (.var i,rest)
    | 2::rest => do
      let (a,t) ← parseTy fuel rest
      let (b,r) ← parseTy fuel t
      return (.arr a b,r)
    | 3::j::rest => do
      let (b,r) ← parseTy fuel rest
      return (.all j b,r)
    | 4::j::f::rest => do
      let (w,r) ← parseTy fuel rest
      return (.app j f w,r)
    | _ => none

def parse : Nat → List Nat → Option (Cert × List Nat)
  | 0,_ => none
  | fuel+1,ls =>
    match ls with
    | 0::i::rest => some (.var i,rest)
    | 1::rest => do
      let (a,t) ← parseTy fuel rest
      let (b,r) ← parse fuel t
      return (.lam a b,r)
    | 2::rest => do
      let (f,t) ← parse fuel rest
      let (x,r) ← parse fuel t
      return (.app f x,r)
    | 3::rest => some (.draw,rest)
    | 4::j::rest => do
      let (b,r) ← parse fuel rest
      return (.gen j b,r)
    | 5::j::rest => do
      let (x,t) ← parseTy fuel rest
      let (b,r) ← parse fuel t
      return (.spec j x b,r)
    | _ => none

theorem tyRoundtrip (a : Ty) (tail : List Nat) (fuel : Nat) (h : tySize a ≤ fuel) :
    parseTy fuel (tyTokens a ++ tail) = some (a,tail) := by
  induction a generalizing tail fuel with
  | ground => cases fuel <;> simp_all [parseTy,tySize,tyTokens]
  | var i => cases fuel <;> simp_all [parseTy,tySize,tyTokens]
  | arr a b ia ib =>
    cases fuel with
    | zero => simp [tySize] at h
    | succ fuel =>
      have ha : tySize a ≤ fuel := by simp [tySize] at h; omega
      have hb : tySize b ≤ fuel := by simp [tySize] at h; omega
      simp [parseTy,tyTokens,List.append_assoc,ia (tyTokens b ++ tail) fuel ha,ib tail fuel hb]
  | all j b ib =>
    cases fuel with
    | zero => simp [tySize] at h
    | succ fuel =>
      have hb : tySize b ≤ fuel := by simp [tySize] at h; omega
      simp [parseTy,tyTokens,ib tail fuel hb]
  | app j f b ib =>
    cases fuel with
    | zero => simp [tySize] at h
    | succ fuel =>
      have hb : tySize b ≤ fuel := by simp [tySize] at h; omega
      simp [parseTy,tyTokens,ib tail fuel hb]

theorem roundtrip (c : Cert) (tail : List Nat) (fuel : Nat) (h : costSize c ≤ fuel) :
    parse fuel (tokens c ++ tail) = some (c,tail) := by
  induction c generalizing tail fuel with
  | var i => cases fuel <;> simp_all [parse,costSize,tokens]
  | draw => cases fuel <;> simp_all [parse,costSize,tokens]
  | lam a b ib =>
    cases fuel with
    | zero => simp [costSize] at h
    | succ fuel =>
      have ha : tySize a ≤ fuel := by simp [costSize] at h; omega
      have hb : costSize b ≤ fuel := by simp [costSize] at h; omega
      simp [parse,tokens,List.append_assoc,tyRoundtrip a (tokens b ++ tail) fuel ha,ib tail fuel hb]
  | app f x iff ixx =>
    cases fuel with
    | zero => simp [costSize] at h
    | succ fuel =>
      have ha : costSize f ≤ fuel := by simp [costSize] at h; omega
      have hb : costSize x ≤ fuel := by simp [costSize] at h; omega
      simp [parse,tokens,List.append_assoc,iff (tokens x ++ tail) fuel ha,ixx tail fuel hb]
  | gen j b ib =>
    cases fuel with
    | zero => simp [costSize] at h
    | succ fuel =>
      have hb : costSize b ≤ fuel := by simp [costSize] at h; omega
      simp [parse,tokens,ib tail fuel hb]
  | spec j a b ib =>
    cases fuel with
    | zero => simp [costSize] at h
    | succ fuel =>
      have ha : tySize a ≤ fuel := by simp [costSize] at h; omega
      have hb : costSize b ≤ fuel := by simp [costSize] at h; omega
      simp [parse,tokens,List.append_assoc,tyRoundtrip a (tokens b ++ tail) fuel ha,ib tail fuel hb]

theorem tokensInjective {a b : Cert} (e : tokens a = tokens b) : a=b := by
  have ea := roundtrip a [] (max (costSize a) (costSize b)) (Nat.le_max_left _ _)
  have eb := roundtrip b [] (max (costSize a) (costSize b)) (Nat.le_max_right _ _)
  rw [e,eb] at ea
  exact (congrArg Prod.fst (Option.some.inj ea)).symm

#print axioms sound
#print axioms extractInfer
#print axioms admittedExtract
#print axioms gradeStable
#print axioms tokensInjective
end FiniteTrace.OperatorCertificate

namespace FiniteTrace.OperatorCertificate
open Aperture.Tier

theorem tyTokensLength (a : Ty) : (tyTokens a).length ≤ 3 * tySize a := by
  induction a <;> simp_all [tyTokens,tySize] <;> omega

theorem tokensLength (c : Cert) : (tokens c).length ≤ 3 * costSize c := by
  induction c <;> simp_all [tokens,costSize] <;> try omega
  case lam a b ih => have h := tyTokensLength a; omega
  case spec j a b ih => have h := tyTokensLength a; omega

theorem tyTokenBound (a : Ty) (i : Nat) (hi : i∈tyTokens a) : i≤tySize a+5 := by
  induction a with
  | ground => simp [tyTokens] at hi; omega
  | var j => simp [tyTokens] at hi; simp [tySize]; omega
  | arr a b ia ib =>
    simp [tyTokens] at hi
    rcases hi with h|h|h
    · simp [tySize]; omega
    · have e := ia h; simp [tySize]; omega
    · have e := ib h; simp [tySize]; omega
  | all j b ib =>
    simp [tyTokens] at hi
    rcases hi with h|h|h
    · simp [tySize]; omega
    · simp [tySize]; omega
    · have e := ib h; simp [tySize]; omega
  | app j f b ib =>
    simp [tyTokens] at hi
    rcases hi with h|h|h|h
    · simp [tySize]; omega
    · simp [tySize]; omega
    · simp [tySize]; omega
    · have e := ib h; simp [tySize]; omega

theorem tokenBound (c : Cert) (i : Nat) (hi : i∈tokens c) : i≤costSize c+5 := by
  induction c with
  | var j => simp [tokens] at hi; simp [costSize]; omega
  | draw => simp [tokens] at hi; omega
  | lam a b ib =>
    simp [tokens] at hi
    rcases hi with h|h|h
    · simp [costSize]; omega
    · have e := tyTokenBound a i h; simp [costSize]; omega
    · have e := ib h; simp [costSize]; omega
  | app f x iff ixx =>
    simp [tokens] at hi
    rcases hi with h|h|h
    · simp [costSize]; omega
    · have e := iff h; simp [costSize]; omega
    · have e := ixx h; simp [costSize]; omega
  | gen j b ib =>
    simp [tokens] at hi
    rcases hi with h|h|h
    · simp [costSize]; omega
    · simp [costSize]; omega
    · have e := ib h; simp [costSize]; omega
  | spec j x b ib =>
    simp [tokens] at hi
    rcases hi with h|h|h|h
    · simp [costSize]; omega
    · simp [costSize]; omega
    · have e := tyTokenBound x i h; simp [costSize]; omega
    · have e := ib h; simp [costSize]; omega

/-- Explicit finite capacity bound for the stage's cert code alphabet/length. -/
theorem stageCapacity {d : Nat} {c : Cert} (h : costSize c ≤ d) :
    (tokens c).length ≤ 3*d ∧ ∀ i∈tokens c, i≤d+5 := by
  exact ⟨Nat.le_trans (tokensLength c) (by omega),fun i hi => by
    have e := tokenBound c i hi
    omega⟩

#print axioms stageCapacity
end FiniteTrace.OperatorCertificate
