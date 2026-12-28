import GradedClocks.Internal.ApertureFactorSound

/-! Logical relations for explicit-ρ erasure. Administrative work runs
against the actual continuation stack. Only ask consumes a visible reply.
There is no constructor for a malformed or blocked result. -/
namespace Aperture.Realize
open Raw
open Aperture.Pure (T Sees Head church)
variable {d : Nat} {b : Body d}

inductive Shows (b : Body d) : Config d → Tree Nat → Prop where
  | done {x} : Shows b (.run x []) .leaf
  | privateStep {x k op t} : visible op = false →
      Shows b (step (rules b) x k 0 op) t → Shows b (.run x (op::k)) t
  | ask {x k f u} : (∀ n, Shows b (step (rules b) x k n (.ask f)) (u n)) →
      Shows b (.run x (.ask f::k)) (.node u)

abbrev Demand (d : Nat) := T → Value d → Prop

def Admin (b : Body d) (x : Value d) (op : Instr d) (Q : Value d → Prop) :=
  ∀ k t, (∀ y, Q y → Shows b (.run y k) t) → Shows b (.run x (op::k)) t

def Arr (b : Body d) (A B : Demand d) : Demand d :=
  fun m f => ∀ n x, A n x → Admin b x (.call f) (B (.app m n))

def All {α : Type} (b : Body d) (A : α → Demand d) : Demand d :=
  fun m f => ∀ i, Admin b f .opening (A i m)

def At (c : Bool) (i : Nat) (A : Demand d) : Demand d :=
  fun m f => ∃ v, atom f = some (c,i,v) ∧ A m v

def Maps (m : Link) (r : Bool) (h : Nat) (A B : Demand d) :=
  ∀ t x, A t x → B t (.guard h m r x)

variable {m : Link} {r : Bool} {h i j : Nat} {A B C D : Demand d} {c : Bool}

theorem atomMap (e : m.get r c i = some j) (pin : c = true → m.get r false 0 = some 0) :
    Maps m r h (At c i A) (At c j A) := by
  rintro t x ⟨v,f,g⟩
  refine ⟨v,?_,g⟩
  cases c with
  | false => simp [atom,f,e]
  | true => simp [atom,f,e,pin rfl]

theorem arrMap (contr : Maps m (!r) h C A) (cov : Maps m r h B D) :
    Maps m r (h+1) (Arr b A B) (Arr b C D) := by
  intro t f hf n x hx k u post
  apply Shows.privateStep rfl
  apply hf n _ (contr n x hx) (.transport h m r::k) u
  intro y hy
  exact .privateStep rfl (post _ (cov _ _ hy))

theorem allMap {α : Type} {F G : α → Demand d}
    (child : ∀ i, Maps (.lift false m) r h (F i) (G i)) :
    Maps m r (h+1) (All b F) (All b G) := by
  intro t f hf i k u post
  apply Shows.privateStep rfl
  apply hf i (.transport h (.lift false m) r::k) u
  intro y hy
  exact .privateStep rfl (post _ (child i _ _ hy))

-- Use agreement on all ports so the same proof covers reverse identity
-- and the lift of identity under each paired opening.
def Identity (m : Link) := ∀ r c i, m.get r c i = some i
def Wraps (h : Nat) (A : Demand d) :=
  ∀ {n m r}, h ≤ n → Identity m → Maps m r n A A

theorem atomWrap : Wraps 0 (At c i A) :=
  fun _ g => atomMap (g _ _ _) (fun _ => g _ _ _)

theorem arrWrap (a : Wraps i A) (g : Wraps j B) :
    Wraps (max i j + 1) (Arr b A B) := by
  intro n m r hn e
  cases n with
  | zero => omega
  | succ n => exact arrMap (a (by omega) e) (g (by omega) e)

theorem allWrap {α : Type} {F : α → Demand d} (child : ∀ i, Wraps h (F i)) :
    Wraps (h+1) (All b F) := by
  intro n m r hn e
  cases n with
  | zero => omega
  | succ n =>
    apply allMap
    intro i
    apply child i (by omega)
    intro s c j
    cases j <;> simp [Link.get,e _ _ _]

theorem selfWrap (a : Wraps h A) (le : h ≤ d) {t x} (f : A t x) : A t (wrap d x) :=
  a le (m := .shift 0) (r := false) (by intro s c j; cases s <;> simp [Link.get]) t x f

end Aperture.Realize
