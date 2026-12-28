import GradedClocks.Internal.AperturePositiveShape

/-! Positive realizers for structural atomic equations and composition.
Pack raw numerical outputs from the final argument backwards, then
supply the exact conjunction proof under the new numerical slots. -/
namespace Aperture.Bridge.Positive
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots NatFlow Values)
open Counter (Comp Arr)
open Syntax (Proper)
variable {n m : Nat} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}

structure Forward (p : PR n) where
  term : Slots n → E
  checked : ∀ Γ v, NatFlow Γ v → Check Γ (term v) (imageTy p)
  sound : ∀ g R ρ v xs, Values ρ v xs →
    Comp g (image g R p xs (p.eval xs)) (.run (term v) ρ)

def atom (p : PR n) (t : imageTy p = jt N)
    (h : ∀ g R xs, image g R p xs (p.eval xs) = Atom g R (p.eval xs) (p.eval xs)) :
    Forward p where
  term := fun _ => .lam Counter.tru
  checked := by
    intro Γ v _
    rw [t]
    exact .lam (.bind .zero (.call (a := N) rfl rfl))
  sound := by
    intro g R ρ v xs _
    rw [h]
    refine ⟨_,.lam,?_⟩
    intro k hk
    obtain ⟨y,hy,ok⟩ := hk (.num 0) ⟨rfl,rfl⟩
    exact ⟨y,.beta (.bind .zero (.call hy)),ok⟩

def up (k : Nat) (v : Slots n) : Slots n := fun i => v i+k

-- λk. k x y, where x and y are the two selected slots.
def pairBody (i j : Nat) : E := .bind (.call 0 (i+1)) (.call 0 (j+2))
def pairTyped {Γ : List Proper} {a b i j}
    (hx : Γ[i]? = some a) (hy : Γ[j]? = some b) :
    Check Γ (.lam (pairBody i j)) (andT a b) :=
  .lam (.bind (a := fn b N) (.call (a := a) rfl hx) (.call (a := b) rfl hy))

theorem pairProof {P Q : PRel} {i j}
    (hx : P (ρ i)) (hy : Q (ρ j)) :
    Both g R P Q (.clos (pairBody i j) ρ) := by
  intro k hk
  obtain ⟨f,hf,good⟩ := hk _ hx
  obtain ⟨y,hy,ok⟩ := good _ hy
  exact ⟨y,.beta (.bind (.call hf) (.call hy)),ok⟩

def join (a b : E) : E := .bind a (.bind b (.lam (pairBody 1 0)))
def joinTyped {Γ A B a b} (ha : Check Γ a A) (hb : Check (A::Γ) b B) :
    Check Γ (join a b) (andT A B) :=
  .bind ha (.bind hb (pairTyped rfl rfl))

theorem joinSound {P Q : PRel} {a b} (ha : Comp g P (.run a ρ))
    (hb : ∀ x, P x → Comp g Q (.run b (extend x ρ))) :
    Comp g (Both g R P Q) (.run (join a b) ρ) := by
  obtain ⟨x,hx,px⟩ := ha
  obtain ⟨y,hy,qy⟩ := hb x px
  exact ⟨_,.bind hx (.bind hy .lam),pairProof px qy⟩

def many : (m : Nat) → (Fin m → Slots n → E) → Slots n → E
  | 0, _, _ => .lam (.ret 0)
  | m+1, cs, v => join (cs 0 v) (many m (fun i => cs i.succ) (up 1 v))

def manyTyped (m : Nat) (ps : Fin m → PR n) (cs : ∀ i, Forward (ps i)) (Γ v)
    (h : NatFlow Γ v) :
    Check Γ (many m (fun i => (cs i).term) v) (bundleT m fun i => imageTy (ps i)) := by
  induction m generalizing Γ v with
  | zero => exact .lam (.ret rfl)
  | succ m ih =>
    exact joinTyped ((cs 0).checked Γ v h)
      (ih (fun i => ps i.succ) (fun i => cs i.succ) _ (up 1 v) (fun i => h i))

theorem manySound (m : Nat) (ps : Fin m → PR n) (cs : ∀ i, Forward (ps i))
    (v xs) (h : Values ρ v xs) :
    Comp g (Bundle g R m fun i => image g R (ps i) xs ((ps i).eval xs))
      (.run (many m (fun i => (cs i).term) v) ρ) := by
  induction m generalizing ρ v with
  | zero => exact ⟨_,.lam,fun x hx => ⟨x,.beta .ret,hx⟩⟩
  | succ m ih =>
    exact joinSound ((cs 0).sound g R ρ v xs h) (fun x _ =>
      ih (ρ := extend x ρ) (fun i => ps i.succ) (fun i => cs i.succ) (up 1 v) (fun i => h i))

def offer (i : Nat) (a : E) : E :=
  .bind a (.lam (.bind (.call 0 (i+2)) (.call 0 2)))

def offerTyped {Γ : List Proper} {i A a}
    (hi : Γ[i]? = some N) (ha : Check Γ a A) :
    Check Γ (offer i a) (exT A) :=
  .bind ha (.lam (.bind (a := fn A N) (.call (a := N) rfl hi) (.call (a := A) rfl rfl)))

theorem offerSound {P : Nat → PRel} {i n a}
    (hi : ρ i = .num n) (ha : Comp g (P n) (.run a ρ)) :
    Comp g (Ex g R P) (.run (offer i a) ρ) := by
  obtain ⟨x,hx,px⟩ := ha
  refine ⟨_,.bind hx .lam,?_⟩
  intro k hk
  obtain ⟨f,hf,good⟩ := hk n
  obtain ⟨y,hy,ok⟩ := good _ px
  rw [← hi] at hf
  exact ⟨y,.beta (.bind (.call hf) (.call hy)),ok⟩

def nest : (m : Nat) → Slots m → E → E
  | 0, _, a => a
  | m+1, v, a => nest m (fun i => v i.succ) (offer (v 0) a)

def nestTyped (m : Nat) (v : Slots m) {Γ A a}
    (h : NatFlow Γ v) (ha : Check Γ a A) :
    Check Γ (nest m v a) (packedT m A) := by
  induction m generalizing a A with
  | zero => exact ha
  | succ m ih =>
    exact ih (fun i => v i.succ) (fun i => h i.succ) (offerTyped (h 0) ha)

theorem eta (xs : Slots (n+1)) : cons (xs 0) (Arith.params xs) = xs := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem nestSound (m : Nat) (v zs : Slots m) (P : Slots m → PRel) {a}
    (h : Values ρ v zs) (ha : Comp g (P zs) (.run a ρ)) :
    Comp g (Packed g R m P) (.run (nest m v a) ρ) := by
  induction m generalizing a with
  | zero =>
    have e : zs = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [e] at ha
    exact ha
  | succ m ih =>
    refine ih (Arith.params v) (Arith.params zs)
      (fun xs => Ex g R fun x => P (cons x xs))
      (fun i => h i.succ) ?_
    refine offerSound (h 0) ?_
    rw [eta]
    exact ha

def fillTyped (m) (ps : Fin m → Slots n → E) (Γ) (v : Slots n) (b) {A}
    (hv : NatFlow Γ v)
    (hp : ∀ j Γ' v', NatFlow Γ' v' → Check Γ' (ps j v') N)
    (hb : Check (List.replicate m N ++ Γ) b A) :
    Check Γ (Arith.fill m ps v b) A := by
  induction m generalizing b with
  | zero => exact hb
  | succ m ih =>
    exact ih (fun i => ps i.succ) _ (fun i => hp i.succ)
      (.bind (hp 0 _ (up m v) (fun i => (Arith.oldTy m _ _).trans (hv i))) hb)

def compBody {f : PR m} {ps : Fin m → PR n}
    (c : Forward f) (cs : ∀ i, Forward (ps i)) (v : Slots n) :=
  nest m Fin.val (join (many m (fun i => (cs i).term) (up m v))
    (c.term (up 1 Fin.val)))

def combine (f : PR m) (ps : Fin m → PR n)
    (c : Forward f) (cs : ∀ i, Forward (ps i)) :
    Forward (.comp f ps) where
  term := fun v => Arith.fill m (fun i => Arith.emit (ps i)) v (compBody c cs v)
  checked := by
    intro Γ v h
    rw [imageTy]
    refine fillTyped m (fun i => Arith.emit (ps i)) Γ v _
      h (fun i => Arith.checked (ps i)) ?_
    exact nestTyped m Fin.val (Arith.newTy m Γ)
      (joinTyped
        (manyTyped m ps cs _ (up m v) (fun i => (Arith.oldTy m _ _).trans (h i)))
        (c.checked _ (up 1 Fin.val) (fun i => Arith.newTy m Γ i)))
  sound := by
    intro g R ρ v xs h
    let zs := fun i => (ps i).eval xs
    let σ := Arith.vector m zs ρ
    have hv : Values σ (up m v) xs := fun i => (Arith.earlier m _ _ _).trans (h i)
    have hz : Values σ Fin.val zs := Arith.added m zs ρ
    have hb : Comp g (image g R (.comp f ps) xs (PR.eval (.comp f ps) xs))
        (.run (compBody c cs v) σ) := by
      rw [image,PR.eval]
      refine nestSound m Fin.val zs _ hz ?_
      exact joinSound (manySound (g := g) (R := R) m ps cs _ _ hv)
        (fun x _ => c.sound g R (extend x σ) (up 1 Fin.val) zs (fun i => hz i))
    obtain ⟨y,hy,ok⟩ := hb
    exact ⟨y,Arith.fillRun g m (fun i => Arith.emit (ps i)) ρ v xs _ y zs
      (fun i σ w => Arith.run g (ps i) σ w xs) h hy,ok⟩

end Aperture.Bridge.Positive
