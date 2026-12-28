import GradedClocks.Internal.ApertureRealize

namespace Aperture.Realize
open Raw
open Aperture.Pure (T Sees Head church power plug sub subPower extend dropShift)
variable {d : Nat} {b : Body d} {A B : Demand d}

def Closed (A : Demand d) := ∀ {m n x}, Head m n → A n x → A m x

theorem arrClosed (h : Closed B) : Closed (Arr b A B) := by
  intro m n f e g u x hx k t post
  exact g u x hx k t (fun y hy => post y (h (.left e) hy))

theorem allClosed {α : Type} {F : α → Demand d} (h : ∀ i, Closed (F i)) :
    Closed (All b F) := by
  intro m n f e g i k t post
  exact g i k t (fun y hy => post y (h i e hy))

theorem atClosed {c i} (a : Closed A) : Closed (At c i A) := by
  rintro m n f e ⟨x,h,g⟩
  exact ⟨x,h,a e g⟩

structure Slot (d : Nat) where
  pred : Demand d
  closed : Closed pred

def X (s : Slot d) := At false 0 s.pred
def Num (b : Body d) := All b (fun s => Arr b (Arr b (X s) (X s)) (Arr b (X s) (X s)))

theorem numWrap : Wraps 3 (Num b) :=
  allWrap fun _ => arrWrap (arrWrap atomWrap atomWrap) (arrWrap atomWrap atomWrap)

theorem numClosed : Closed (Num b) := by
  unfold Num
  apply allClosed
  intro s
  apply arrClosed
  apply arrClosed
  exact atClosed (A := s.pred) (c := false) (i := 0) s.closed

theorem iter {s : Slot d} {f x g v} (hg : Arr b (X s) (X s) f g) (hv : X s x v)
    (n : Nat) (le : 1 ≤ d) : Admin b v (.loop n g) (X s (power f x n)) := by
  induction n generalizing x v with
  | zero =>
    intro k t post
    exact .privateStep rfl (post v hv)
  | succ n ih =>
    intro k t post
    apply Shows.privateStep rfl
    have w := selfWrap (arrWrap (b := b) (i := 0) (j := 0) atomWrap atomWrap) le hg
    apply w x _ hv (.loop n g::k) t
    intro y hy
    have eq : power f x (n+1) = power f (.app f x) n := by
      clear ih post
      induction n with
      | zero => rfl
      | succ n h => exact congrArg (T.app f) h
    rw [eq] at post
    exact ih hy k t post

theorem numOK (le : 3 ≤ d) (n) : Num b (church n) (.num n true) := by
  intro s k t post
  let R := X s
  have a : Wraps 0 R := atomWrap
  have g : Wraps 1 (Arr b R R) := arrWrap a a
  apply Shows.privateStep rfl
  apply post
  apply selfWrap (arrWrap g g) (by omega)
  intro f u hf l v cont
  apply Shows.privateStep rfl
  apply cont
  apply selfWrap g (by omega)
  intro x y hx j w finish
  apply Shows.privateStep rfl
  apply iter hf hx n (by omega) j w
  intro z hz
  apply finish
  have c : Closed (X s) := atClosed (A := s.pred) (c := false) (i := 0) s.closed
  apply c (.left .beta)
  unfold plug
  rw [sub,subPower]
  change X s (.app (.lam (power (Pure.shift f) (.var 0) n)) x) z
  apply c .beta
  unfold plug
  rw [subPower]
  change X s (power (plug (Pure.shift f) x) x n) z
  rw [dropShift]
  exact hz

def Payload (b : Body d) : Demand d := fun m x => ∀ t, Sees m t →
  (x = .endMark ∧ t = .leaf) ∨
  ∃ f u, x = .gate f ∧ t = .node u ∧ ∀ n,
    Shows b (.run (wrap d (.num n true)) [.call (wrap d f),.observe]) (u n)

def Ground (b : Body d) := At false 0 (Payload b)

theorem payloadClosed : Closed (Payload b) :=
  fun h g t obs => g t ((Factor.headIff h).mp obs)

theorem observe {m x t} (h : Ground b m x) (e : Sees m t) :
    Shows b (.run x [.observe]) t := by
  obtain ⟨v,eq,g⟩ := selfWrap (h := 0) atomWrap (Nat.zero_le d) h
  apply Shows.privateStep rfl
  rcases g t e with ⟨rfl,rfl⟩ | ⟨f,u,rfl,rfl,more⟩
  · rw [step,show (rules b).d = d from rfl,eq]
    exact .done
  · rw [step,show (rules b).d = d from rfl,eq]
    exact .ask more

theorem terminal : Ground b .z .dot := by
  refine ⟨.endMark,rfl,?_⟩
  intro t e
  cases e with
  | stop => exact .inl ⟨rfl,rfl⟩
  | beta g => cases g

theorem gate (le : 4 ≤ d) {m f} (hf : Arr b (Num b) (Ground b) m f) :
    Ground b (.q m) (.tag false 0 (.gate f)) := by
  refine ⟨_,rfl,?_⟩
  intro t e
  cases e with
  | beta g => cases g
  | @ask _ u g =>
    refine .inr ⟨f,u,rfl,rfl,?_⟩
    intro n
    have w := selfWrap (arrWrap numWrap atomWrap) (by omega) hf
    exact w (church n) _ (selfWrap numWrap (by omega) (numOK (by omega) n))
      [.observe] _ (fun x hx => observe hx (g n))

end Aperture.Realize
