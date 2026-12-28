import GuardedSequent.Semantics.Interpret
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope
/-! Deterministic translation from stock syntax to the finite guarded
calculus. The same template supplies every comprehension witness. -/
namespace RichGentzen
open Z3Source

abbrev Names := S → Nat → E

def enter (χ : Names) (s : S) : Names :=
  fun t i => if t = s then
    if i = 0 then .slot 0 else (χ t (i-1)).up 0
  else (χ t i).up 0

def num (χ : Names) : NumTm → E
  | .var i => χ .nat i
  | .zero => .zero
  | .succ x => .succ (num χ x)
  | .add x y => .add (num χ x) (num χ y)
  | .mul x y => .mul (num χ x) (num χ y)

def obj (χ : Names) : Tm → E
  | .num t => num χ t
  | .setVar s i => χ (.set s) i

def form (χ : Names) : Fm → E
  | .bot => .bot
  | .eq s x y => .equality s (obj χ x) (obj χ y)
  | .mem _ x y => .ap (obj χ y) (obj χ x)
  | .neg a => .neg (form χ a)
  | .imp a b => .arr (form χ a) (form χ b)
  | .and a b => .conj (form χ a) (form χ b)
  | .or a b => .disj (form χ a) (form χ b)
  | .all s a => .all s.level (.arr (.guard s (.slot 0)) (form (enter χ s) a))
  | .ex s a => .ex s.level (.conj (.guard s (.slot 0)) (form (enter χ s) a))

variable {k : Nat} {s : S} {c : Ctx} {α : Type} {χ : Names} {ρ : α → Env k} {B : Base k α}

def Fits (B : Base k α) (c : Ctx) (χ : Names) (ρ : α → Env k) : Prop :=
  ∀ s i, c.allows s = true → i < c.depth s → OT B s (χ s i) (fun r => ρ r s i)

theorem Fits.more (f : Fits B c χ ρ) (g : s.level < k) :
    Fits (B.more s g) (c.push s) (enter χ s) (fun r => ins (ρ r.2) s 0 r.1) := by
  intro t i b d
  rw [Ctx.allows_push] at b
  rw [OpenWf.depth b] at d
  by_cases h : t = s
  · subst t
    cases i with
    | zero =>
      simp only [enter, ↓reduceIte, ins_here]
      exact OT.first B g
    | succ i =>
      simp only [enter, ↓reduceIte, Nat.succ_ne_zero, Nat.add_one_sub_one, ins_tail]
      exact (f s i b (by simpa [under] using d)).push g
  · simp only [enter,h,↓reduceIte,ins_ne _ _ _ _ _ h]
    exact (f t i b (by simpa [under,h] using d)).push g

theorem allowed (l : c.length = k) (a : c.allows s = true) : s.level < k :=
  l ▸ (of_decide_eq_true a : s.level < c.length)

theorem Fits.num (f : Fits B c χ ρ) (hk : 1 < k) (x : NumTm) (p : x.wf c = true) :
    OT B .nat (RichGentzen.num χ x) (fun r => nv (ρ r) x) := by
  induction x with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at p
    exact f _ _ p.1 p.2
  | zero => exact OT.zero _ (lv_nat hk)
  | succ _ ih => exact (ih p).succ
  | add _ _ ih jh =>
    simp only [NumTm.wf,Bool.and_eq_true] at p
    exact (ih p.1).add (jh p.2)
  | mul _ _ ih jh =>
    simp only [NumTm.wf,Bool.and_eq_true] at p
    exact (ih p.1).mul (jh p.2)

theorem Fits.obj (f : Fits B c χ ρ) (hk : 1 < k) {x : Tm} (p : x.has c s = true) :
    OT B s (RichGentzen.obj χ x) (fun r => tv (ρ r) s x) := by
  rcases (OpenWf.tm_has x c s).mp p with ⟨g,h⟩
  subst s
  cases x with
  | num x => exact f.num hk x g
  | setVar t i =>
    simp only [Tm.wf,Bool.and_eq_true,decide_eq_true_eq] at g
    simpa only [Tm.ty,RichGentzen.obj,tv,↓reduceIte] using f (.set t) i g.1 g.2

theorem Fits.form (f : Fits B c χ ρ) (hk : 1 < k) (l : c.length = k)
    {a : Fm} (p : a.wf c = true) :
    FT B (RichGentzen.form χ a) (fun r => ev (ρ r) a) := by
  induction a generalizing α B c χ with
  | bot => exact FT.bot B
  | eq s _ _ =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (f.obj hk p.1.2).eqGuard hk (allowed l p.1.1) (f.obj hk p.2)
  | mem s _ _ =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (f.obj hk p.2).ap (f.obj hk p.1.2)
  | neg _ ih => exact (ih f l p).neg
  | imp _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih f l p.1).imp (jh f l p.2)
  | and _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih f l p.1).and (jh f l p.2)
  | or _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih f l p.1).or (jh f l p.2)
  | all s a ih =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    have hs := allowed l p.1
    have q := ih (f.more hs) (by rw [Ctx.push_length,l]) p.2
    exact FT.all hs (((OT.first B hs).good hk hs).imp q)
  | ex s a ih =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    have hs := allowed l p.1
    have q := ih (f.more hs) (by rw [Ctx.push_length,l]) p.2
    exact FT.ex hs (((OT.first B hs).good hk hs).and q)

def namesOf (r : Env k) : Names := fun s i => tag (r s i)

theorem baseFits (r : Env k) (l : c.length = k) : Fits (plain k) c (namesOf r) (fun _ => r) :=
  fun s i a _ => OT.const _ (r s i) (allowed l a)

theorem stockOffer (r : Env k) (hk : 1 < k) (l : c.length = k)
    (g : c.allows s = true) {a : Fm} (p : a.wf (c.push s) = true) :
    Offered s (fun u => (Good s u).conj (ev (ins r s 0 u) a)) := by
  have hs := allowed l g
  have t := ((baseFits r l).more hs).form hk (by rw [Ctx.push_length,l]) p
  exact FT.offer hs (((OT.first (plain k) hs).good hk hs).and t) ()
end RichGentzen
