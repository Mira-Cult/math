import GradedClocks.Internal.ApertureRealizePorts

namespace Aperture.Realize
open Raw
open Aperture.Pure (T)
variable {d i j : Nat} {b : Body d} {A B : Demand d} {p q : Prog}
  {m n : T} {l : List (Value d)}

-- Child annotations receive the parent's remaining depth minus one,
-- possibly more than the child's own height. Never restart a child
-- with a newly minimized annotation.
def Builds (b : Body d) (l : List (Value d)) (p : Prog) (Q : Value d → Prop) :=
  ∀ (a : Nat) (h : p.height ≤ a) (w : p.width ≤ d) x,
    Admin b x (.build ⟨a,p,h,w⟩ l) Q

theorem variableOK {Q : Value d → Prop} {y} (e : l[i]? = some y) (g : Q y) :
    Builds b l (.var i) Q := by
  intro a h w x k t post
  apply Shows.privateStep rfl
  change Shows b (pick l (min i (l.length-1)) k) t
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  rw [Nat.min_eq_left (by omega),pick,e]
  exact post y g

theorem lamOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j + 1 ≤ d)
    (body : ∀ u y, A u y → Builds b (y::l) p (B (.app m u))) :
    Builds b l (.bind p) (Arr b A B m) := by
  intro a h w x k t post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply post
  apply selfWrap (arrWrap wa wb) size
  intro u y hy k' t' post'
  apply Shows.privateStep rfl
  exact body u y hy _ _ _ _ _ _ post'

theorem feedOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j + 1 ≤ d)
    (f : Builds b l p (Arr b A B m)) (g : Builds b l q (A n)) :
    Builds b l (.feed p q) (B (.app m n)) := by
  intro a h w x k t post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply f
  intro y hy
  apply Shows.privateStep rfl
  apply g
  intro v hv
  exact selfWrap (arrWrap wa wb) size hy n v hv k t post

def raised (d : Nat) (l : List (Value d)) := l.map (Box.guard d (.shift 1) false)

theorem genOK {α : Type} {F : α → Demand d}
    (wF : ∀ a, Wraps i (F a)) (size : i+1 ≤ d)
    (body : ∀ a, Builds b (raised d l) p (F a m)) :
    Builds b l (.bind p) (All b F m) := by
  intro a h w x k t post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply post
  apply selfWrap (allWrap wF) size
  intro u k' t' post'
  apply Shows.privateStep rfl
  exact body u _ _ _ _ _ _ post'

theorem zOK (e : l[i]? = some (wrap d .dot)) :
    Builds b l (.var i) (Ground b .z) :=
  variableOK e (selfWrap (A := Ground b) atomWrap (Nat.zero_le d) terminal)

theorem qOK (size : 5 ≤ d) (e : l[i]? = some (wrap d .dot))
    (arg : Builds b l p (Arr b (Num b) (Ground b) m)) :
    Builds b l (.feed (.var i) p) (Ground b (.q m)) := by
  let A := Arr b (Num b) (Ground b)
  have a : Wraps 4 A := arrWrap numWrap atomWrap
  have w : Wraps 0 (Ground b) := atomWrap
  -- The dot can be called at the q port. The result is a delayed gate.
  have dot : ∀ n f, A n f → Admin b f (.call .dot) (Ground b (.q n)) := by
    intro n f hf k t post
    exact .privateStep rfl (post _ (selfWrap w (Nat.zero_le _) (gate (by omega) hf)))
  let Q := fun f => ∀ n v, A n v → Admin b v (.call f) (Ground b (.q n))
  have lift (u : Nat) (le : 4 ≤ u) {f} (hf : Q f) : Q (wrap (u+1) f) := by
    intro n v hv k t post
    apply Shows.privateStep rfl
    have eq : Identity (.shift 0) := by intro r c j; cases r <;> simp [Link.get]
    apply hf n _ (a le eq n v hv) (.transport u (.shift 0) false :: k) t
    intro y hy
    exact .privateStep rfl (post _ (w (Nat.zero_le _) eq _ _ hy))
  have keep {f} (hf : Q f) : Q (wrap d f) := by
    rw [show wrap d f = wrap (d-1+1) f by rw [Nat.sub_add_cancel (by omega)]]
    exact lift _ (by omega) hf
  intro a' h width x k t post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply variableOK e (keep dot)
  intro y hy
  apply Shows.privateStep rfl
  apply arg
  intro v hv
  exact keep hy _ _ hv k t post

def Root (b : Body d) (m : T) := Builds b [wrap d .dot] b.p (Ground b m)

theorem launch {t} (h : Root b m) (obs : Pure.Sees m t) : Shows b start t := by
  apply Shows.privateStep rfl
  cases b with
  | mk n p sz w => exact h n sz w _ [.observe] t (fun _ hx => observe hx obs)

end Aperture.Realize
