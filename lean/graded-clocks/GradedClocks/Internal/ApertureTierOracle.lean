import GradedClocks.Internal.ApertureTierRuns
import GradedClocks.Internal.ApertureOracleStream

/-! The original addressed witness language, with arbitrary finite-grade
typing rules. Terms, jobs, stream executions and observations are
unchanged. The supplied ceiling applies to specialization sites. -/
namespace Aperture.Tier.Native.Ask
open Aperture.Pure (S extend)
open Aperture.Pure.Oracle (E IsValue SetV Data Total Eval Run numbers valueEval valueTotal
  initial numericResult result followTask)

inductive Check (g : Nat) : List Ty → E → Ty → Type where
  | ret {Γ : List Ty} {i a} : Γ[i]? = some a → Check g Γ (.ret i) a
  | lam {Γ m a b} : Check g (a::Γ) m b → Check g Γ (.lam m) (.arr a b)
  | zero {Γ} : Check g Γ .zero .ground
  | succ {Γ : List Ty} {i} : Γ[i]? = some .ground → Check g Γ (.succ i) .ground
  | call {Γ : List Ty} {i j a b} : Γ[i]? = some (.arr a b) → Γ[j]? = some a →
      Check g Γ (.call i j) b
  | bind {Γ m b a c} : Check g Γ m a → Check g (a::Γ) b c → Check g Γ (.bind m b) c
  | recN {Γ : List Ty} {i j l a} : Γ[i]? = some a →
      Γ[j]? = some (.arr .ground (.arr a a)) → Γ[l]? = some .ground → Check g Γ (.recN i j l) a
  | gen {Γ : List Ty} {j m a} : IsValue m → Check g (Γ.map (rename (bump j))) m a →
      Check g Γ m (.all j a)
  -- Name a non-value with bind before specializing its result.
  | spec {Γ m j a} (x : Ty) : j ≤ g → IsValue m → Check g Γ m (.all j a) →
      Check g Γ m (inst j 0 x a)

def alg : Alg SetV where
  base := numbers
  arrow P Q f := ∀ x, P x → Total (.invoke f x) Q
  forallR _ A v := ∀ i, A i v
  ap _ F x := F x

theorem strict : Strict alg := by intro _ _ _; rfl

abbrev Meaning (α : Dict SetV) (a : Ty) := sem alg a α

variable {α : Dict SetV} {Γ : List Ty} {ρ : Pure.Oracle.Env} {x : Data}
  {m : E} {a : Ty} {g : Nat}

theorem iterTotal {z h} (hz : Meaning α a z)
    (hh : Meaning α (.arr .ground (.arr a a)) h) (n : Nat) :
    Total (.iter z h n) (Meaning α a) := by
  induction n with
  | zero => exact Total.leaf .base hz
  | succ i ih =>
    apply ih.chain (f := .advance h i) _ Eval.step
    intro x hx
    have v := hh (.num i) ⟨i,rfl⟩
    exact v.chain (f := fun y => .invoke y x) (fun _ e => e x hx) Eval.advance

def Matches (α : Dict SetV) (Γ : List Ty) (ρ : Pure.Oracle.Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → Meaning α a (ρ i)

theorem Matches.add (h : Matches α Γ ρ) (e : Meaning α a x) :
    Matches α (a::Γ) (extend x ρ) := by
  intro i b f
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj f
    subst b; exact e
  | succ i => exact h (i := i) f

theorem Matches.weak (h : Matches α Γ ρ) (j : Nat) (Y : Obj SetV j) :
    Matches (push α j Y) (Γ.map (rename (bump j))) ρ := by
  intro i b h'
  rw [List.getElem?_map] at h'
  cases e : Γ[i]? with
  | none => simp [e] at h'
  | some u =>
    rw [e] at h'
    have eq : rename (bump j) u = b := Option.some.inj h'
    rw [←eq,Meaning,viaSem alg (Via.bumped α j Y)]
    exact h e

theorem Check.total (d : Check g Γ m a) (h : Matches α Γ ρ) :
    Total (.run m ρ) (Meaning α a) := by
  induction d generalizing α ρ with
  | ret e => exact Total.leaf .ret (h e)
  | lam _ ih =>
    apply Total.leaf .lam
    intro x hx
    exact (ih (h.add hx)).map Eval.beta (fun _ e => e)
  | zero => exact Total.leaf .zero ⟨0,rfl⟩
  | succ e =>
    obtain ⟨n,l⟩ := h e
    exact Total.leaf (.succ l) ⟨n+1,rfl⟩
  | call f x => exact (h f _ (h x)).map Eval.call (fun _ e => e)
  | @bind _ _ b _ _ _ _ ih jh =>
    exact (ih h).chain (f := fun x => .run b (extend x ρ))
      (fun _ hx => jh (h.add hx)) Eval.bind
  | recN z f i =>
    obtain ⟨n,e⟩ := h i
    exact (iterTotal (h z) (h f) n).map (Eval.recN e) (fun _ v => v)
  | gen v _ ih =>
    apply Total.leaf (valueEval v _)
    intro Y
    exact valueTotal v (ih (h.weak _ Y))
  | spec x _ _ _ ih =>
    rw [Meaning,semInst strict]
    exact (ih h).map (fun e => e) (fun _ e => e _)

def defaultArgs : Dict SetV
  | 0 => fun _ => numbers
  | _+1 => fun _ _ => numbers

theorem oracleOK (α) : Matches α [.arr .ground .ground] initial := by
  intro i a e
  cases i with
  | succ i => simp at e
  | zero =>
    have eq : Ty.arr .ground .ground = a := Option.some.inj e
    subst a
    intro v hv
    obtain ⟨i,rfl⟩ := hv
    refine ⟨_,Eval.read,?_⟩
    intro x hx
    cases hx with
    | @next _ _ n r => cases r; exact ⟨n,rfl⟩

structure Source (g : Nat) where
  term : E
  typed : Check g [.arr .ground .ground] term .ground

theorem Source.terminates (w : Source g) :
    ∃ q, Eval (.run w.term initial) (result q) := by
  obtain ⟨t,h,r⟩ := w.typed.total (oracleOK defaultArgs)
  obtain ⟨q,rfl⟩ := numericResult r
  exact ⟨q,h⟩

noncomputable def Source.tree (w : Source g) := Classical.choose w.terminates

theorem Source.evaluates (w : Source g) : Eval (.run w.term initial) (result w.tree) :=
  Classical.choose_spec w.terminates

theorem Source.runOn (w : Source g) (r) :
    Run r (.run w.term initial) (.num (Addressed.task w.tree r)) := by
  rw [← followTask]
  exact w.evaluates.runOn r

theorem Source.exact (w : Source g) (r n) :
    Run r (.run w.term initial) (.num n) ↔ n = Addressed.task w.tree r :=
  ⟨fun h => Data.num.inj (h.unique (w.runOn r)),fun e => e.symm ▸ w.runOn r⟩

open Aperture.Pure.Oracle (pureK seq pairK stepK recK advance compile raw)
open Aperture.Pure.Online (zero succ)
abbrev write := encode .reader
def K (a : Ty) := Ty.arr a Next

def zeroTyped (Γ : List Ty) : CBV g Γ zero N := .gen trivial (.lam (.lam (.var rfl)))

def specializeNum {w} (a : Ty) (d : CBV g Γ w N) :
    CBV g Γ w (.arr (.arr a a) (.arr a a)) :=
  .spec (j := 0) (a := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
    a (Nat.zero_le _) d

def succTyped (Γ : List Ty) : CBV g Γ succ (.arr N N) :=
  .lam (.gen trivial (.lam (.lam (.app (a := .var 0) (.var rfl)
    (.app (a := .var 0) (.app (a := .arr (.var 0) (.var 0))
      (specializeNum (.var 0) (.var rfl)) (.var rfl)) (.var rfl))))))

section
variable {b : Ty} {m f : S}

def returnTyped (d : CBV g Γ m a) : CBV g Γ (.app pureK m) (M a) :=
  .app (a := a) (.lam (.lam (.lam
    (.app (a := N) (.app (a := a) (.var rfl) (.var rfl)) (.var rfl))))) d

def seqTyped (d : CBV g Γ m (M a)) (h : CBV g Γ f (.arr a (M b))) : CBV g Γ (seq m f) (M b) :=
  .app (a := .arr a (M b)) (.app (a := M a)
    (.lam (.lam (.lam (.lam
      (.app (a := K a) (.app (a := N) (.var rfl) (.var rfl))
        (.lam (.lam (.app (a := K b) (.app (a := N)
          (.app (a := a) (.var rfl) (.var rfl)) (.var rfl)) (.var rfl))))))))) d) h

def Step (a : Ty) := Ty.arr N (M (.arr a (M a)))
def Select (a : Ty) := Ty.arr N (.arr (M a) (M a))
def Pack (a : Ty) := Ty.arr (Select a) (M a)

def advanceTyped (Γ : List Ty) (a : Ty) :
    CBV g (M a::N::Select a::Pack a::N::Step a::Γ) advance (.arr a (M a)) :=
  .lam (seqTyped (a := .arr a (M a)) (.app (a := N) (.var rfl) (.var rfl))
    (.lam (.app (a := a) (.var rfl) (.var rfl))))

def stepTyped (Γ : List Ty) (a : Ty) :
    CBV g (N::Step a::Γ) stepK (.arr (Pack a) (Pack a)) :=
  .lam (.lam (.app (a := Select a) (.var rfl) (.lam (.lam
    (.app (a := M a) (.app (a := N) (.var rfl)
      (.app (a := N) (succTyped _) (.var rfl)))
      (seqTyped (.var rfl) (advanceTyped Γ a)))))))

def pairTyped (Γ : List Ty) (a : Ty) :
    CBV g Γ pairK (.arr N (.arr (M a) (Pack a))) :=
  .lam (.lam (.lam (.app (a := M a) (.app (a := N) (.var rfl) (.var rfl)) (.var rfl))))

def recTyped (Γ : List Ty) (a : Ty) :
    CBV g Γ recK (.arr a (.arr (Step a) (.arr N (M a)))) :=
  .lam (.lam (.lam (.app (a := Select a)
    (.app (a := Pack a) (.app (a := .arr (Pack a) (Pack a))
      (specializeNum (Pack a) (.var rfl)) (stepTyped _ a))
      (.app (a := M a) (.app (a := N) (pairTyped _ a) (zeroTyped _)) (returnTyped (.var rfl))))
    (.lam (.lam (.var rfl))))))

end

structure Translated (g : Nat) (Γ : List Ty) (m : E) (a : Ty) where
  code : CBV g (Γ.map write) (compile m) (M (write a))
  value : IsValue m → CBV g (Γ.map write) (raw m) (write a)

def fromValue (v : IsValue m) (d : CBV g (Γ.map write) (raw m) (write a)) : Translated g Γ m a :=
  ⟨by
    have e : compile m = .app pureK (raw m) := by cases m <;> first | rfl | contradiction
    rw [e]; exact returnTyped d,fun _ => d⟩

theorem lookupTy {i : Nat} (h : Γ[i]? = some a) : (Γ.map write)[i]? = some (write a) := by
  rw [List.getElem?_map,h]; rfl

theorem bumpTy (Γ : List Ty) (j : Nat) :
    (Γ.map write).map (rename (bump j)) = (Γ.map (rename (bump j))).map write := by
  simp only [List.map_map,Function.comp_def,write,encodeRename]

def Check.translate {g Γ m a} (d : Check g Γ m a) : Translated g Γ m a := by
  match d with
  | .ret e => exact fromValue (by trivial) (.var (lookupTy e))
  | .lam b => exact fromValue (by trivial) (.lam b.translate.code)
  | .zero => exact fromValue (by trivial) (zeroTyped _)
  | .succ e => exact ⟨returnTyped (.app (succTyped _) (.var (lookupTy e))),fun h => False.elim h⟩
  | .call f x => exact ⟨.app (.var (lookupTy f)) (.var (lookupTy x)),fun h => False.elim h⟩
  | .bind p q => exact ⟨seqTyped p.translate.code (.lam q.translate.code),fun h => False.elim h⟩
  | .recN z h n =>
    exact ⟨.app (.app (.app (recTyped _ _) (.var (lookupTy z))) (.var (lookupTy h)))
      (.var (lookupTy n)),fun g => False.elim g⟩
  | .gen v b =>
    apply fromValue v
    apply CBV.gen
    · cases m <;> first | trivial | contradiction
    · rw [bumpTy]
      exact b.translate.value v
  | .spec x jg v b =>
    apply fromValue v
    unfold write
    rw [encodeInst]
    exact .spec _ jg (b.translate.value v)

open Aperture.Tier.F3 (annotation level)

/-- Old library closures use only the two original namespaces. Occurring
inside a graded context does not give them additional free arguments. -/
def embed {Δ : List Syntax.Proper} {v b} (one : 1 ≤ g) (d : Pure.CBV Δ v b) :
    CBV g (Δ.map annotation) v (annotation b) := by
  match d with
  | .var h => exact .var (by rw [List.getElem?_map,h]; rfl)
  | .lam d => exact .lam (embed one d)
  | .app f x => exact .app (embed one f) (embed one x)
  | .draw => exact .draw
  | .gen v d =>
    apply CBV.gen v
    rw [← F3.context]
    exact embed one d
  | .spec x d =>
    rw [← F3.specialized]
    exact .spec _ (Nat.le_trans (by unfold level; split <;> omega) one) (embed one d)

def legacy {Δ : List Syntax.Proper} {v b} (one : 1 ≤ g) (d : Pure.Oracle.Check Δ v b) :
    Check g (Δ.map annotation) v (annotation b) := by
  match d with
  | .ret h => exact .ret (by rw [List.getElem?_map,h]; rfl)
  | .lam d => exact .lam (legacy one d)
  | .zero => exact .zero
  | .succ h => exact .succ (by rw [List.getElem?_map,h]; rfl)
  | .call (a := a) f x =>
    exact .call (a := annotation a) (by rw [List.getElem?_map,f]; rfl)
      (by rw [List.getElem?_map,x]; rfl)
  | .bind d b => exact .bind (legacy one d) (legacy one b)
  | .recN z h i =>
    exact .recN (by rw [List.getElem?_map,z]; rfl) (by rw [List.getElem?_map,h]; rfl)
      (by rw [List.getElem?_map,i]; rfl)
  | .gen v d =>
    apply Check.gen v
    rw [← F3.context]
    exact legacy one d
  | .spec x v d =>
    rw [← F3.specialized]
    exact .spec _ (Nat.le_trans (by unfold level; split <;> omega) one) v (legacy one d)

def fromOld (w : Pure.Oracle.Source) : Source 1 :=
  ⟨w.term,legacy (Nat.le_refl _) w.typed⟩

theorem oldTree (w : Pure.Oracle.Source) : (fromOld w).tree = w.tree :=
  w.unique (fromOld w).evaluates

open Aperture.Pure.Online (Library Test seedTerm forceOK forceTyped readOK readTyped interpreted)
open Aperture.Pure (Runs)
variable {e : Test} (L : Library e) (w : Source g)

def widen {g h Γ m a} (le : g ≤ h) (d : CBV g Γ m a) : CBV h Γ m a := by
  match d with
  | .var e => exact .var e
  | .lam u => exact .lam (widen le u)
  | .app f x => exact .app (widen le f) (widen le x)
  | .draw => exact .draw
  | .gen v d => exact .gen v (widen le d)
  | .spec x jg d => exact .spec x (Nat.le_trans jg le) (widen le d)

def Source.termS : S := seedTerm L (compile w.term)

/-- The source may itself have ceiling zero. The old library only
needs one, so the combined ceiling is max 1 g. -/
def Source.readerTyped : CBV (max 1 g) [] (w.termS L) I :=
  .app (a := annotation Pure.Online.Read) (.lam (.app (a := annotation Pure.Online.Reply)
    (.app (a := N) (widen (Nat.le_max_right _ _) w.typed.translate.code)
      (embed (Nat.le_max_left _ _) (L.empty.typed [Pure.Online.Read])))
      (embed (Nat.le_max_left _ _) (forceTyped L))))
    (embed (Nat.le_max_left _ _) (readTyped L []))

theorem Source.readerRuns : Runs (Pure.start (w.termS L)) (Cache.reader e w.tree []) := by
  rw [← interpreted]
  apply Runs.app
  apply Runs.lam
  apply Runs.arg
  apply readOK L
  intro r hr
  apply Runs.fn
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Pure.Oracle.realizes w.evaluates hr
  intro f hf
  apply Runs.arg
  apply L.empty.sound
  intro σ hσ
  apply Runs.fn
  apply hf [] σ hσ
  intro z hz
  apply Runs.arg
  apply forceOK L hr
  intro h hh
  exact .fn (hz h _ hh)

end Aperture.Tier.Native.Ask
