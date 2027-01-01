import GradedClocks.Internal.ApertureTierEmit

/-! Plan-independent semantic core. Raw and decorated physical
compilers share exactly the same wire and transport arguments. -/
namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
open Aperture.Pure (T Sees Head church)
/-- A runtime has a fixed width and wire interpreter, but its plan
representation and action selector are arbitrary. -/
structure Runtime (P : Type) (g d : Nat) where
  root : Nat → P
  select : P → Nat → Nat → Action P (Stencil g)

def Runtime.rules {P : Type} {g d : Nat} (b : Runtime P g d) : Rules P (Stencil g) :=
  ⟨d,b.root,b.select,fun w _=>Raw.decide w⟩

abbrev visible {P W : Type} : Op P W→Bool := queryVisible

variable {P : Type} {gM d : Nat} {b : Runtime P gM d}

inductive Shows (b : Runtime P gM d) : State P (Stencil gM) → Tree Nat → Prop where
  | done {x} : Shows b (.run x []) .leaf
  | privateStep {x k op t} : visible op = false →
      Shows b (step (Runtime.rules b) x k 0 op) t → Shows b (.run x (op::k)) t
  | ask {x k f u} : (∀ n, Shows b (step (Runtime.rules b) x k n (.ask f)) (u n)) →
      Shows b (.run x (.ask f::k)) (.node u)

abbrev Demand (P : Type) (gM : Nat) := T → Box P (Stencil gM) → Prop

def Admin (b : Runtime P gM d) (x : Box P (Stencil gM)) (op : Op P (Stencil gM)) (Q : Box P (Stencil gM) → Prop) :=
  ∀ k t, (∀ y, Q y → Shows b (.run y k) t) → Shows b (.run x (op::k)) t

def Arr (b : Runtime P gM d) (A B : Demand P gM) : Demand P gM :=
  fun m f => ∀ n x, A n x → Admin b x (.call f) (B (.app m n))

def All {α : Type} (b : Runtime P gM d) (A : α → Demand P gM) : Demand P gM :=
  fun m f => ∀ i, Admin b f .opening (A i m)

def At (c : Nat) (i : Nat) (A : Demand P gM) : Demand P gM :=
  fun m f => ∃ v, atom f = some (c,i,v) ∧ A m v

def Maps (m : Link) (r : Bool) (h : Nat) (A B : Demand P gM) :=
  ∀ t x, A t x → B t (.guard h m r x)

variable {m : Link} {r : Bool} {h i j : Nat} {A B C D : Demand P gM} {c : Nat}

theorem atomMap (e : m.get r c i = some j) (pin : c ≠ 0 → m.get r (c-1) 0 = some 0) :
    Maps m r h (At c i A) (At c j A) := by
  rintro t x ⟨v,f,g⟩
  refine ⟨v,?_,g⟩
  cases c with
  | zero => simp [atom,f,e]
  | succ c => simp [atom,f,e]; exact pin (Nat.succ_ne_zero _)

theorem arrMap (contr : Maps m (!r) h C A) (cov : Maps m r h B D) :
    Maps m r (h+1) (Arr b A B) (Arr b C D) := by
  intro t f hf n x hx k u post
  apply Shows.privateStep rfl
  apply hf n _ (contr n x hx) (.transport h m r::k) u
  intro y hy
  exact .privateStep rfl (post _ (cov _ _ hy))

theorem allMap {α : Type} {F G : α → Demand P gM}
    (child : ∀ i, Maps (.lift none m) r h (F i) (G i)) :
    Maps m r (h+1) (All b F) (All b G) := by
  intro t f hf i k u post
  apply Shows.privateStep rfl
  apply hf i (.transport h (.lift none m) r::k) u
  intro y hy
  exact .privateStep rfl (post _ (child i _ _ hy))

-- Use agreement on all ports so the same proof covers reverse identity
-- and the lift of identity under each paired opening.
def Identity (m : Link) := ∀ r c i, m.get r c i = some i
def Wraps (h : Nat) (A : Demand P gM) :=
  ∀ {n m r}, h ≤ n → Identity m → Maps m r n A A

theorem atomWrap : Wraps 0 (At c i A) :=
  fun _ g => atomMap (g _ _ _) (fun _ => g _ _ _)

theorem arrWrap (a : Wraps i A) (g : Wraps j B) :
    Wraps (max i j + 1) (Arr b A B) := by
  intro n m r hn e
  cases n with
  | zero => omega
  | succ n => exact arrMap (a (by omega) e) (g (by omega) e)

theorem allWrap {α : Type} {F : α → Demand P gM} (child : ∀ i, Wraps h (F i)) :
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

end Aperture.Graded.ParametricRealize

namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
open Aperture.Pure (T Sees Head church power plug sub subPower extend dropShift)
variable {P : Type} {gM d : Nat} {b : Runtime P gM d} {A B : Demand P gM}

def Closed (A : Demand P gM) := ∀ {m n x}, Head m n → A n x → A m x

theorem arrClosed (h : Closed B) : Closed (Arr b A B) := by
  intro m n f e g u x hx k t post
  exact g u x hx k t (fun y hy => post y (h (.left e) hy))

theorem allClosed {α : Type} {F : α → Demand P gM} (h : ∀ i, Closed (F i)) :
    Closed (All b F) := by
  intro m n f e g i k t post
  exact g i k t (fun y hy => post y (h i e hy))

theorem atClosed {c i} (a : Closed A) : Closed (At c i A) := by
  rintro m n f e ⟨x,h,g⟩
  exact ⟨x,h,a e g⟩

structure Slot (P : Type) (gM : Nat) where
  pred : Demand P gM
  closed : Closed pred

def X (s : Slot P gM) := At 0 0 s.pred
def Num (b : Runtime P gM d) := All b (fun s => Arr b (Arr b (X s) (X s)) (Arr b (X s) (X s)))

theorem numWrap : Wraps 3 (Num b) :=
  allWrap fun _ => arrWrap (arrWrap atomWrap atomWrap) (arrWrap atomWrap atomWrap)

theorem numClosed : Closed (Num b) := by
  unfold Num
  apply allClosed
  intro s
  apply arrClosed
  apply arrClosed
  exact atClosed (A := s.pred) (c := 0) (i := 0) s.closed

theorem iter {s : Slot P gM} {f x g v} (hg : Arr b (X s) (X s) f g) (hv : X s x v)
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
  apply selfWrap (d:=d) (arrWrap g g) (by omega)
  intro f u hf l v cont
  apply Shows.privateStep rfl
  apply cont
  apply selfWrap (d:=d) g (by omega)
  intro x y hx j w finish
  apply Shows.privateStep rfl
  apply iter hf hx n (by omega) j w
  intro z hz
  apply finish
  have c : Closed (X s) := atClosed (A := s.pred) (c := 0) (i := 0) s.closed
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

def Payload (b : Runtime P gM d) : Demand P gM := fun m x => ∀ t, Sees m t →
  (x = .endMark ∧ t = .leaf) ∨
  ∃ f u, x = .gate f ∧ t = .node u ∧ ∀ n,
    Shows b (.run (wrap d (.num n true)) [.call (wrap d f),.observe]) (u n)

def Ground (b : Runtime P gM d) := At 0 0 (Payload b)

theorem payloadClosed : Closed (Payload b) :=
  fun h g t obs => g t ((Tier.Factor.headIff h).mp obs)

theorem observe {m x t} (h : Ground b m x) (e : Sees m t) :
    Shows b (.run x [.observe]) t := by
  obtain ⟨v,eq,g⟩ := selfWrap (h := 0) atomWrap (Nat.zero_le d) h
  apply Shows.privateStep rfl
  rcases g t e with ⟨rfl,rfl⟩ | ⟨f,u,rfl,rfl,more⟩
  · rw [step,show (Runtime.rules b).d = d from rfl,eq]
    exact .done
  · rw [step,show (Runtime.rules b).d = d from rfl,eq]
    exact .ask more

theorem terminal : Ground b .z .dot := by
  refine ⟨.endMark,rfl,?_⟩
  intro t e
  cases e with
  | stop => exact .inl ⟨rfl,rfl⟩
  | beta g => cases g

theorem gate (le : 4 ≤ d) {m f} (hf : Arr b (Num b) (Ground b) m f) :
    Ground b (.q m) (.tag 0 0 (.gate f)) := by
  refine ⟨_,rfl,?_⟩
  intro t e
  cases e with
  | beta g => cases g
  | @ask _ u g =>
    refine .inr ⟨f,u,rfl,rfl,?_⟩
    intro n
    have w := selfWrap (d:=d) (arrWrap numWrap atomWrap) (by omega) hf
    exact w (church n) _ (selfWrap (d:=d) numWrap (by omega) (numOK (b:=b) (by omega) n))
      [.observe] _ (fun x hx => observe hx (g n))

end Aperture.Graded.ParametricRealize
namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
variable {P : Type} {gM d i j z : Nat} {b : Runtime P gM d} {A B C D : Demand P gM} {w u : (Wire gM)} {r : Bool} {c : Nat}

def Through (b : Runtime P gM d) (w : (Wire gM)) (z : Nat) (r : Bool) (A B : Demand P gM) :=
  ∀ (n : Nat) (h : w.height ≤ n) t x, A t x →
    Admin b x (.wire ⟨n,w,h⟩ z r) (B t)

def Both (b : Runtime P gM d) (w : (Wire gM)) (z : Nat) (A B : Demand P gM) :=
  Through b w z false A B ∧ Through b w z true B A

theorem blank (g : Maps (gap z) (!r) d A B) : Through b .blank z r A B := by
  intro n h t x hx k s post
  exact .privateStep rfl (post _ (g t x hx))

def Saved (A : Demand P gM) : Demand P gM := fun t x => saved x = true ∧ A t x

def pin (c : Nat) (z : Nat) :=
  if c != 0 then Link.lift (some (c-1)) (.shift (z-1)) else Link.shift z

theorem hitOK (hc : c ≤ gM) (depth : c ≠ 0 → z ≠ 0)
    (forward : Maps (pin c z) false d A B) (reverse : Maps (pin c z) true d B A) :
    Both b (.hit ⟨c,Nat.lt_succ_of_le hc⟩) z (At c z (Saved A)) B := by
  have valid : (c != 0 && z == 0) = false := by cases c <;> simp_all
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

def Stable (d : Nat) (A : Demand P gM) := ∀ t x, A t x → A t (wrap d x)

theorem stable (w : Wraps i A) (h : i ≤ d) : Stable d A :=
  fun _ _ => selfWrap w h

theorem arrow (f : Through b w z (!r) C A) (g : Through b u z r B D)
    (src : Stable d (Arr b A B)) (dst : Stable d (Arr b C D)) :
    Through b (.arr w u) z r (Arr b A B) (Arr b C D) := by
  intro n h t x hx k s post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,Raw.decide]
  apply post
  apply dst
  intro a y hy l v cont
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules]
  apply f _ _ a y hy
  intro p hp
  apply src t x hx a p hp
  intro q hq
  exact g _ _ _ _ hq _ _ cont

theorem paired {α : Type} {F G : α → Demand P gM}
    (child : ∀ a, Through b w (z+1) r (F a) (G a))
    (src : Stable d (All b F)) (dst : Stable d (All b G)) :
    Through b (.pair w) z r (All b F) (All b G) := by
  intro n h t x hx k s post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,Raw.decide]
  apply post
  apply dst
  intro a l v cont
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules]
  apply src t x hx a
  intro y hy
  exact child a _ _ _ _ hy _ _ cont

end Aperture.Graded.ParametricRealize
namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
open Aperture.Tier.Factor (Cut cut)
variable {P : Type} {gM d i j k l z : Nat} {b : Runtime P gM d} {A B C D : Demand P gM} {w u : Cut} {c : Nat}

structure Cast (b : Runtime P gM d) (z : Nat) (w : Cut)
    (i j : Nat) (A B : Demand P gM) : Prop where
  src : Wraps i A
  dst : Wraps j B
  moves : i ≤ d → j ≤ d → ∀ ok : w.color ≤ gM, Both b (cut w ok) z A B

theorem unmarked {x y} (f : (gap z).get true c x = some y)
    (g : (gap z).get false c y = some x)
    (s : c ≠ 0 → (gap z).get true (c-1) 0 = some 0)
    (t : c ≠ 0 → (gap z).get false (c-1) 0 = some 0) :
    Cast b z .blank 0 0 (At c x A) (At c y A) where
  src := atomWrap
  dst := atomWrap
  moves _ _ _ := ⟨blank (atomMap f s),blank (atomMap g t)⟩

theorem marked (depth : c ≠ 0 → z ≠ 0) (wB : Wraps j B)
    (f : j ≤ d → Maps (pin c z) false d A B)
    (g : j ≤ d → Maps (pin c z) true d B A) :
    Cast b z (.hit c) 0 j (At c z (Saved A)) B where
  src := atomWrap
  dst := wB
  moves _ h ok := hitOK ok depth (f h) (g h)

theorem Cast.arr (f : Cast b z w i j A B) (g : Cast b z u k l C D) :
    Cast b z (.arr w u) (max i k + 1) (max j l + 1) (Arr b A C) (Arr b B D) where
  src := arrWrap f.src g.src
  dst := arrWrap f.dst g.dst
  moves h e ok := by
    have x := f.moves (by omega) (by omega) (Nat.max_le.mp ok).1
    have y := g.moves (by omega) (by omega) (Nat.max_le.mp ok).2
    have a := stable (arrWrap (b := b) f.src g.src) h
    have r := stable (arrWrap (b := b) f.dst g.dst) e
    exact ⟨arrow x.2 y.1 a r,arrow x.1 y.2 r a⟩

theorem Cast.all {α : Type} {F G : α → Demand P gM}
    (a : ∀ t, Cast b (z+1) w i j (F t) (G t)) :
    Cast b z (.all w) (i+1) (j+1) (All b F) (All b G) where
  src := allWrap fun t => (a t).src
  dst := allWrap fun t => (a t).dst
  moves h e ok := by
    have x := fun t => (a t).moves (by omega) (by omega) ok
    have s := stable (allWrap (b := b) (F := F) fun t => (a t).src) h
    have r := stable (allWrap (b := b) (F := G) fun t => (a t).dst) e
    exact ⟨paired (fun t => (x t).1) s r,paired (fun t => (x t).2) r s⟩

end Aperture.Graded.ParametricRealize

namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
open Aperture.Pure (T)
variable {P : Type} {gM d : Nat} {b : Runtime P gM d}
  {l : List (Box P (Stencil gM))} {p f v : P} {i j : Nat}
  {A B : Demand P gM} {m n : T}

def Builds (b : Runtime P gM d) (l : List (Box P (Stencil gM))) (p : P)
    (Q : Box P (Stencil gM)→Prop) :=
  ∀ x, Admin b x (.build p l) Q

theorem variableOK {Q : Box P (Stencil gM) → Prop} {y}
    (sel : b.select p l.length 0=.pick i) (e : l[i]?=some y) (g : Q y) :
    Builds b l p Q := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel,pick,e]
  exact post y g

theorem lamOK (sel : b.select p l.length 0=.bind f)
    (wa : Wraps i A) (wb : Wraps j B) (size : max i j + 1 ≤ d)
    (body : ∀ u y, A u y → Builds b (y::l) f (B (.app m u))) :
    Builds b l p (Arr b A B m) := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply post
  apply selfWrap (d:=d) (arrWrap wa wb) size
  intro u y hy k' t' post'
  apply Shows.privateStep rfl
  exact body u y hy _ _ _ post'

theorem feedOK (sel : b.select p l.length 0=.feed f v)
    (wa : Wraps i A) (wb : Wraps j B) (size : max i j+1≤d)
    (hf : Builds b l f (Arr b A B m)) (hv : Builds b l v (A n)) :
    Builds b l p (B (.app m n)) := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply hf
  intro y hy
  apply Shows.privateStep rfl
  apply hv
  intro z hz
  exact selfWrap (d:=d) (arrWrap wa wb) size hy n z hz k t post

def raised (d : Nat) (l : List (Box P (Stencil gM))) :=
  l.map (Box.guard d (.shift 1) false)

theorem genOK {α : Type} {F : α→Demand P gM}
    (sel : b.select p l.length 0=.bind f) (wF : ∀ a, Wraps i (F a))
    (size : i+1≤d) (body : ∀ a, Builds b (raised d l) f (F a m)) :
    Builds b l p (All b F m) := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply post
  apply selfWrap (d:=d) (allWrap wF) size
  intro y k' t' post'
  apply Shows.privateStep rfl
  exact body y _ _ _ post'

theorem zOK (sel : b.select p l.length 0=.pick i)
    (e : l[i]?=some (wrap d .dot)) :
    Builds b l p (Ground b .z) :=
  variableOK sel e (selfWrap (A:=Ground b) atomWrap (Nat.zero_le d) terminal)

theorem qOK (sel : b.select p l.length 0=.feed f v)
    (pSel : b.select f l.length 0=.pick i)
    (size : 5≤d) (e : l[i]?=some (wrap d .dot))
    (arg : Builds b l v (Arr b (Num b) (Ground b) m)) :
    Builds b l p (Ground b (.q m)) := by
  let A := Arr b (Num b) (Ground b)
  have a : Wraps 4 A := arrWrap numWrap atomWrap
  have w : Wraps 0 (Ground b) := atomWrap
  have dot : ∀ n f, A n f → Admin b f (.call .dot) (Ground b (.q n)) := by
    intro n f hf k t post
    exact .privateStep rfl (post _ (selfWrap (d:=d) w (Nat.zero_le _) (gate (by omega) hf)))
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
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply variableOK pSel e (keep dot)
  intro y hy
  apply Shows.privateStep rfl
  apply arg
  intro z hz
  exact keep hy _ _ hz k t post

theorem openOK {α : Type} {F : α→Demand P gM} {w : Wire gM} {ok : w.height≤d}
    (sel : b.select p l.length 0=.seal f ⟨d,w,ok⟩)
    (src : Stable d (All b F)) (hf : Builds b l f (All b F m)) (a : α)
    (g : Through b w 0 false (F a) B) : Builds b l p (B m) := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply hf
  intro y hy
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules]
  apply src m y hy a
  intro z hz
  exact g _ _ _ _ hz _ _ post

theorem replayOK {α : Type} {F : α→Demand P gM}
    (sel : b.select p l.length 0=.replay f)
    (src : Stable d (All b F)) (hf : Builds b l f (All b F m)) (a : α)
    (g : Maps (gap 1) true d (F a) B) : Builds b l p (B m) := by
  intro x k t post
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply hf
  intro y hy
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules]
  apply src m y hy a
  intro z hz
  exact .privateStep rfl (post _ (g m z hz))

theorem launch {t : Tree Nat} (h : Builds b [wrap d .dot] (b.root 0) (Ground b m))
    (obs : Pure.Sees m t) : Shows b start t := by
  apply Shows.privateStep rfl
  exact h _ [.observe] t (fun _ hx => observe hx obs)

#print axioms variableOK
#print axioms qOK
#print axioms openOK
#print axioms launch
end Aperture.Graded.ParametricRealize
