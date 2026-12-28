import GradedClocks.Internal.ApertureRealizeBuild

namespace Aperture.Realize
open Raw
variable {d i j z : Nat} {b : Body d} {A B C D : Demand d} {w u : Wire} {r c : Bool}

def Through (b : Body d) (w : Wire) (z : Nat) (r : Bool) (A B : Demand d) :=
  ∀ (n : Nat) (h : w.height ≤ n) t x, A t x →
    Admin b x (.wire ⟨n,w,h⟩ z r) (B t)

def Both (b : Body d) (w : Wire) (z : Nat) (A B : Demand d) :=
  Through b w z false A B ∧ Through b w z true B A

theorem blank (g : Maps (gap z) (!r) d A B) : Through b .blank z r A B := by
  intro n h t x hx k s post
  exact .privateStep rfl (post _ (g t x hx))

def Saved (A : Demand d) : Demand d := fun t x => saved x = true ∧ A t x

def pin (c : Bool) (z : Nat) :=
  if c then Link.lift true (.shift (z-1)) else Link.shift z

theorem hitOK (depth : c = true → z ≠ 0)
    (forward : Maps (pin c z) false d A B) (reverse : Maps (pin c z) true d B A) :
    Both b (.hit c) z (At c z (Saved A)) B := by
  have valid : (c && z == 0) = false := by cases c <;> simp_all
  constructor
  · intro n h t x hx k s post
    obtain ⟨y,eq,save,g⟩ := selfWrap (A := At c z (Saved A)) atomWrap (Nat.zero_le d) hx
    apply Shows.privateStep rfl
    change Shows b (hit d z false c x k) s
    simp only [hit,valid,eq,save,Bool.false_eq_true,ite_false,beq_self_eq_true,
      Bool.and_self,ite_true]
    exact post _ (forward t y g)
  · intro n h t x hx k s post
    apply Shows.privateStep rfl
    change Shows b (hit d z true c x k) s
    simp only [hit,valid,Bool.false_eq_true,ite_false,ite_true]
    apply post
    exact selfWrap (A := At c z (Saved A)) atomWrap (Nat.zero_le d)
      ⟨_,rfl,rfl,reverse t x hx⟩

def Stable (d : Nat) (A : Demand d) := ∀ t x, A t x → A t (wrap d x)

theorem stable (w : Wraps i A) (h : i ≤ d) : Stable d A :=
  fun _ _ => selfWrap w h

theorem arrow (f : Through b w z (!r) C A) (g : Through b u z r B D)
    (src : Stable d (Arr b A B)) (dst : Stable d (Arr b C D)) :
    Through b (.arr w u) z r (Arr b A B) (Arr b C D) := by
  intro n h t x hx k s post
  apply Shows.privateStep rfl
  simp only [step,rules,Raw.decide]
  apply post
  apply dst
  intro a y hy l v cont
  apply Shows.privateStep rfl
  simp only [step,rules]
  apply f _ _ a y hy
  intro p hp
  apply src t x hx a p hp
  intro q hq
  exact g _ _ _ _ hq _ _ cont

theorem paired {α : Type} {F G : α → Demand d}
    (child : ∀ a, Through b w (z+1) r (F a) (G a))
    (src : Stable d (All b F)) (dst : Stable d (All b G)) :
    Through b (.pair w) z r (All b F) (All b G) := by
  intro n h t x hx k s post
  apply Shows.privateStep rfl
  simp only [step,rules,Raw.decide]
  apply post
  apply dst
  intro a l v cont
  apply Shows.privateStep rfl
  simp only [step,rules]
  apply src t x hx a
  intro y hy
  exact child a _ _ _ _ hy _ _ cont

theorem openOK {α : Type} {F : α → Demand d} {l p t}
    (src : Stable d (All b F)) (f : Builds b l p (All b F t)) (a : α)
    (g : Through b w 0 false (F a) B) :
    Builds b l (.seal p w) (B t) := by
  intro n h e x k s post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply f
  intro y hy
  apply Shows.privateStep rfl
  simp only [step,rules]
  apply src t y hy a
  intro v hv
  exact g _ _ _ _ hv _ _ post

theorem replayOK {α : Type} {F : α → Demand d} {l p t}
    (src : Stable d (All b F)) (f : Builds b l p (All b F t)) (a : α)
    (g : Maps (gap 1) true d (F a) B) :
    Builds b l (.replay p) (B t) := by
  intro n h e x k s post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply f
  intro y hy
  apply Shows.privateStep rfl
  simp only [step,rules]
  apply src t y hy a
  intro v hv
  exact .privateStep rfl (post _ (g t v hv))

end Aperture.Realize
