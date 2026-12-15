import ApertureArrowSafe
import ApertureGradedRank

/-! Simple arrows as *pure tree makers*. The machine has no operation
that observes a computed ground value inside a program. It only
observes after the outer computation has returned. -/
namespace Aperture.Arrow.Pure
open Graded (step wrap atom start)

inductive Ty where
  | o
  | arr (u v : Ty)
  deriving Repr

open Ty (o)
infixr:62 " ⇒ₜ " => Ty.arr

def depth : Ty → Nat
  | .o => 0
  | .arr u v => max (depth u) (depth v) + 1

def num (a : Ty) := (a ⇒ₜ a) ⇒ₜ a ⇒ₜ a
def query (a : Ty) := (num a ⇒ₜ o) ⇒ₜ o

theorem numDepth (a : Ty) : depth (num a) = depth a + 2 := by
  simp [num,depth]

theorem queryDepth (a : Ty) : depth (query a) = depth a + 4 := by
  simp [query,depth,numDepth]

def El : Ty → Type
  | .o => Tree Nat
  | .arr u v => El u → El v

def iterate {X : Type} : Nat → (X → X) → X → X
  | 0, _, x => x
  | n+1, f, x => iterate n f (f x)

def church (a : Ty) (n : Nat) : El (num a) := @iterate (El a) n
def oracle (a : Ty) : El (query a) :=
  fun k => Tree.node fun n => k (church a n)

def Internal : I → Prop
  | .ask _ => False
  | _ => True

inductive Walk (d : Nat) : S → S → Prop where
  | nil {s} : Walk d s s
  | go {x : V} {i : I} {k : List I} {s} (a : Nat) (_ : Internal i) :
    Walk d (Graded.step (board d) x k a i) s → Walk d (.run x (i::k)) s

theorem Walk.thenDo {d : Nat} {x y z : S} (p : Walk d x y) (q : Walk d y z) : Walk d x z := by
  induction p with
  | nil => exact q
  | go a hi _ ih => exact .go a hi (ih q)

def View (d : Nat) : Tree Nat → V → Prop
  | .leaf, v => Graded.atom v = some (0,0,.endMark)
  | .node t, v =>
    ∃ f, Graded.atom v = some (0,0,.gate f) ∧
      ∀ n k, ∃ y,
        Walk d (.run (Graded.wrap d (.num n true)) (.call (Graded.wrap d f)::k)) (.run y k) ∧
        View d (t n) y

def Real (d : Nat) : (a : Ty) → V → El a → Prop
  | .o, v, t => View d t v
  | .arr a b, v, t =>
    ∀ x u, Real d a x u → ∀ k, ∃ y,
      Walk d (.run x (.call v::k)) (.run y k) ∧ Real d b y (t u)

variable {d : Nat} {a b : Ty} {v : V}

theorem viewGuard {h : Nat} {r : Bool} {t : Tree Nat} (p : View d t v) :
    View d t (.guard h (.shift 0) r v) := by
  cases t with
  | leaf => exact (identityAtom ..).mpr p
  | node t =>
    obtain ⟨f,hf,k⟩ := p
    exact ⟨f,(identityAtom ..).mpr hf,k⟩

theorem realGuard {h : Nat} (r : Bool) (bnd : depth a ≤ h)
    {t : El a} (p : Real d a v t) : Real d a (.guard h (.shift 0) r v) t := by
  induction a generalizing h r v with
  | o => exact viewGuard p
  | arr a b ua ub =>
    rw [depth] at bnd
    cases h with
    | zero => omega
    | succ h =>
      intro x u hx k
      obtain ⟨y,e,hy⟩ := p _ u (ua (!r) (show depth a ≤ h by omega) hx)
        (.transport h (.shift 0) r::k)
      exact ⟨_,.go 0 True.intro (e.thenDo (.go 0 True.intro .nil)),ub r (show depth b ≤ h by omega) hy⟩

theorem protect (bnd : depth a ≤ d) {t : El a} (p : Real d a v t) :
    Real d a (Graded.wrap d v) t := realGuard false bnd p

theorem repeats {f : V} {F : El a → El a}
    (bnd : depth (a ⇒ₜ a) ≤ d) (hf : Real d (a ⇒ₜ a) f F)
    (n : Nat) {x : V} {t : El a} (hx : Real d a x t) (k : List I) :
    ∃ y, Walk d (.run x (.loop n f::k)) (.run y k) ∧ Real d a y (iterate n F t) := by
  induction n generalizing x t with
  | zero => exact ⟨_,.go 0 True.intro .nil,hx⟩
  | succ n ih =>
    obtain ⟨y,p,hy⟩ := protect bnd hf x t hx (.loop n f::k)
    obtain ⟨z,q,hz⟩ := ih hy
    exact ⟨z,.go 0 True.intro (p.thenDo q),hz⟩

theorem realNumber (n : Nat) (bnd : depth (num a) ≤ d) :
    Real d (num a) (Graded.wrap d (.num n true)) (church a n) := by
  apply protect bnd
  intro f F hf k
  have sub : depth (a ⇒ₜ a) ≤ d := by rw [numDepth] at bnd; simp only [depth]; omega
  refine ⟨Graded.wrap d (.iter n f),.go 0 True.intro .nil,protect sub ?_⟩
  intro x t hx j
  obtain ⟨y,p,hy⟩ := repeats sub hf n hx j
  exact ⟨y,.go 0 True.intro p,hy⟩

theorem realOracle (bnd : depth (query a) ≤ d) :
    Real d (query a) (Graded.wrap d .dot) (oracle a) := by
  apply protect bnd
  intro f F hf k
  refine ⟨Graded.wrap d (.tag 0 0 (.gate f)),.go 0 True.intro .nil,?_⟩
  apply viewGuard
  refine ⟨f,rfl,?_⟩
  intro n j
  have p : depth (num a ⇒ₜ o) ≤ d := by simp [query,depth] at bnd ⊢; omega
  have q : depth (num a) ≤ d := by simp [depth] at p; omega
  exact protect p hf _ (church a n) (realNumber n q) j

theorem realEnd (d : Nat) : Real d o (Graded.wrap d .dot) (.leaf : Tree Nat) := by
  exact viewGuard (v:=.dot) (t:=.leaf) rfl

end Aperture.Arrow.Pure


/-! A typed term with no extra source operation. Every variable selection
is the actual lexical entry. The same last slot gives either z or Q. -/
namespace Aperture.Arrow.Pure
open Graded (step wrap atom start)
open Ty (o)

def Env : List Ty → Type
  | [] => Unit
  | a::g => El a × Env g

inductive Slot : List Ty → Ty → Type where
  | now : Slot (a::g) a
  | old : Slot g a → Slot (b::g) a

inductive Tm : List Ty → Ty → Type where
  | last : Tm g o
  | ask (a : Ty) : Tm g (query a)
  | var : Slot g a → Tm g a
  | lam : Tm (a::g) b → Tm g (a ⇒ₜ b)
  | app : Tm g (a ⇒ₜ b) → Tm g a → Tm g b

variable {g : List Ty} {a b : Ty} {d : Nat}

def Slot.use : {g : List Ty} → {a : Ty} → Slot g a → Env g → El a
  | _, _, .now, e => e.1
  | _, _, .old i, e => i.use e.2

def Slot.index : {g : List Ty} → {a : Ty} → Slot g a → Nat
  | _, _, .now => 0
  | _, _, .old i => i.index + 1

def Tm.den : {g : List Ty} → {a : Ty} → Tm g a → Env g → El a
  | _, _, .last, _ => (Tree.leaf : Tree Nat)
  | _, _, .ask b, _ => oracle b
  | _, _, .var i, e => i.use e
  | _, _, .lam t, e => fun x => t.den (x,e)
  | _, _, .app f x, e => f.den e (x.den e)

def Tm.launch : {g : List Ty} → {a : Ty} → Tm g a → Nat
  | _, _, .lam t => t.launch + 1
  | _, _, .app f x => max f.launch x.launch + 1
  | _, _, _ => 0

def Tm.width : {g : List Ty} → {a : Ty} → Tm g a → Nat
  | _, _, .last => 0
  | _, _, .ask b => depth (query b)
  | _, a, .var _ => depth a
  | _, _, @Tm.lam a _ b t => max (depth (a ⇒ₜ b)) t.width
  | _, _, @Tm.app _ a b f x => max (depth (a ⇒ₜ b)) (max f.width x.width)

def Fits (d : Nat) : (g : List Ty) → List V → Env g → Prop
  | [], l, _ => l = [Graded.wrap d .dot]
  | _::_, [], _ => False
  | a::g, v::l, e => Real d a v e.1 ∧ Fits d g l e.2

theorem outside {l : List V} {e : Env g} (r : Fits d g l e) :
    l[g.length]? = some (Graded.wrap d .dot) := by
  induction g generalizing l with
  | nil => change l = _ at r; subst l; rfl
  | cons a g ih =>
    cases l with
    | nil => contradiction
    | cons y l => exact ih r.2

theorem entry (i : Slot g a) {l : List V} {e : Env g} (r : Fits d g l e) :
    ∃ v, l[i.index]? = some v ∧ Real d a v (i.use e) := by
  induction i generalizing l with
  | now =>
    cases l with
    | nil => contradiction
    | cons y l => exact ⟨y,rfl,r.1⟩
  | old i ih =>
    cases l with
    | nil => contradiction
    | cons y l => exact ih r.2

theorem fetch {l : List V} {v : V} {i : Nat} (e : l[i]? = some v)
    (d n : Nat) (x : V) (k : List I) :
    Walk d (.run x (.build n l::k)) (.run v k) := by
  have hi : i < l.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.getElem?_eq_none h] at e
    contradiction
  cases n with
  | zero =>
    apply Walk.go i
    · exact True.intro
    simp [board,Graded.step,select,Graded.pick,Nat.mod_eq_of_lt hi,e]
    exact .nil
  | succ n =>
    apply Walk.go (i*5)
    · exact True.intro
    simp [board,Graded.step,select,Graded.pick,Nat.mod_eq_of_lt hi,e]
    exact .nil

theorem evaluate (t : Tm g a) (ctl : t.width ≤ d) {e : Env g} {l : List V}
    (r : Fits d g l e) {m : Nat} (ok : t.launch ≤ m) (x : V) (k : List I) :
    ∃ v, Walk d (.run x (.build m l::k)) (.run v k) ∧ Real d a v (t.den e) := by
  induction t generalizing m x k l with
  | last => exact ⟨_,fetch (outside r) d m x k,realEnd d⟩
  | ask a => exact ⟨_,fetch (outside r) d m x k,realOracle ctl⟩
  | var i =>
    obtain ⟨y,p,q⟩ := entry i r
    exact ⟨_,fetch p d m x k,q⟩
  | @lam a g b t ih =>
    rw [Tm.width] at ctl
    rw [Tm.launch] at ok
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨Graded.wrap d (.clos m l),.go 1 True.intro .nil,protect (Nat.max_le.mp ctl).1 ?_⟩
      intro y u hy j
      obtain ⟨z,p,q⟩ := ih (Nat.max_le.mp ctl).2 (e:=(u,e)) (l:=y::l) ⟨hy,r⟩
        (Nat.le_of_succ_le_succ ok) y j
      exact ⟨z,.go 0 True.intro p,q⟩
  | @app g a b f w ih jh =>
    rw [Tm.width] at ctl
    rw [Tm.launch] at ok
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨cf,tf⟩ := Nat.max_le.mp ctl
      obtain ⟨tf,tw⟩ := Nat.max_le.mp tf
      obtain ⟨of',ow⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ ok)
      obtain ⟨y,p,hy⟩ := ih tf r of' x (.second m l::k)
      obtain ⟨z,q,hz⟩ := jh tw r ow y (.call (Graded.wrap d y)::k)
      obtain ⟨v,u,hv⟩ := protect cf hy z _ hz k
      exact ⟨v,.go 2 True.intro (p.thenDo (.go 0 True.intro (q.thenDo u))),hv⟩

end Aperture.Arrow.Pure


/-! Compare real Ask trees with the complete physical or Graded.prompt tree. -/
namespace Aperture.Arrow.Pure
open Graded (step wrap atom start clock accessible branch unfoldBranch prompt Edge)
open Tree
open Ty (o)

variable {d : Nat} {s t : S}

noncomputable def price (full : Bool) (s : S) (acc : Acc (Graded.Edge (board d)) s) :=
  Graded.branch (fun i => full || Graded.prompt i) s acc

noncomputable def block (d : Nat) (full : Bool) :=
  price full Graded.start (Graded.accessible (stops d))

theorem erased {i : I} (e : Graded.prompt i = false) (x : V) (k : List I) (d n : Nat) :
    Graded.step (board d) x k n i = Graded.step (board d) x k 0 i := by
  cases i <;> try contradiction
  all_goals try rfl
  case loop n f => cases n <;> rfl

theorem samePrice (full : Bool) {s t : S} (e : s=t) (u : Acc (Graded.Edge (board d)) s)
    (v : Acc (Graded.Edge (board d)) t) : price full _ u ≼ price full _ v := by
  cases e; exact Tree.refl _

theorem visited (full : Bool) (p : Walk d s t) (h : Acc (Graded.Edge (board d)) s) :
    ∃ j, price (d:=d) full t j ≼ price full s h := by
  induction p with
  | nil => exact ⟨h,Tree.refl _⟩
  | @go x i k u a _ _ ih =>
    let hs (n : Nat) := h.inv (Graded.Edge.move x k i n)
    obtain ⟨j,e⟩ := ih (hs a)
    refine ⟨j,Tree.trans e ?_⟩
    unfold price
    rw [Graded.unfoldBranch]
    simp only
    split
    · exact Tree.child (fun n => price full _ (hs n)) a
    · rename_i z
      have u : Graded.prompt i = false := by cases b : Graded.prompt i <;> simp_all
      have eq := erased u x k d a
      exact samePrice full eq _ _

theorem covers (full : Bool) (y : Tree Nat) {x : V} (v : View d y x)
    (h : Acc (Graded.Edge (board d)) (.run x [.observe])) :
    y ≼ price full _ h := by
  induction y generalizing x with
  | leaf => exact True.intro
  | node t ih =>
    obtain ⟨f,p,hy⟩ := v
    have w : Walk d (.run x [.observe]) (.run x [.ask f]) := by
      apply Walk.go 0
      · exact True.intro
      simp only [Graded.step,board,Graded.clock,(identityAtom d false x (.gate f)).mpr p,Graded.wrap]
      exact .nil
    obtain ⟨j,u⟩ := visited full w h
    apply Tree.trans _ u
    unfold price
    rw [Graded.unfoldBranch]
    simp only [Graded.prompt,Bool.or_true,ite_true]
    intro n
    obtain ⟨z,r,s⟩ := hy n [.observe]
    obtain ⟨l,b⟩ := visited full r (j.inv (Graded.Edge.move x [] (.ask f) n))
    exact ⟨n,Tree.trans (ih n s l) b⟩

theorem readback (m : Tm [] o) (e : m.width ≤ d) (full : Bool) :
    m.den () ≼ block d full := by
  obtain ⟨v,p,hv⟩ := evaluate m e (e:=()) (l:=[Graded.wrap d .dot]) rfl
    (Nat.le_refl _) .dot [.observe]
  have w : Walk d Graded.start (.run v [.observe]) := .go m.launch True.intro p
  obtain ⟨j,t⟩ := visited full w (Graded.accessible (stops d))
  exact Tree.trans (covers full _ hv j) t

end Aperture.Arrow.Pure


/-! Pointwise tree formation. No suspension at ground is required. -/
namespace Aperture.Arrow.Pure
open Ty (o)
open Tm (app lam var)
open Aperture.Arrow.Pure.Slot (old now)

def lifted (a : Ty) : (b : Ty) → {g : List Ty} → Tm g ((num a ⇒ₜ b) ⇒ₜ b)
  | .o, _ => .ask a
  | .arr _ y, _ =>
    lam (lam (app (lifted a y) (lam
      (app (app (var (old (old now))) (var now)) (var (old now))))))

def product : (a : Ty) → (Nat → El a) → El a
  | .o, f => Tree.node f
  | .arr _ b, f => fun x => product b (fun n => f n x)

theorem liftedDen (a b : Ty) {g : List Ty} (e : Env g) (k : El (num a ⇒ₜ b)) :
    (lifted a b).den e k = product b (fun n => k (church a n)) := by
  induction b generalizing g with
  | o => rfl
  | arr x y _ ih =>
    funext u
    simp only [lifted,Tm.den,Slot.use,product]
    exact ih (g:=x::(num a ⇒ₜ x ⇒ₜ y)::g) (u,k,e) (fun n => k n u)

theorem liftedWidth (a b : Ty) {g : List Ty} (e : depth b ≤ depth a) :
    (lifted a b (g:=g)).width ≤ depth a + 4 := by
  induction b generalizing g with
  | o => simp [lifted,Tm.width,queryDepth]
  | arr x y _ ih =>
    rw [depth] at e
    simp only [lifted,Tm.width,depth,numDepth]
    have h := ih (g:=x::(num a ⇒ₜ x ⇒ₜ y)::g) (by omega)
    omega

def A : Nat → Ty
  | 0 => o
  | n+1 => A n ⇒ₜ A n

@[simp] theorem depthA (m : Nat) : depth (A m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [A,depth,ih]

def tick : Tm [] (A 1) := lam (app (.ask o) (lam (var (old now))))

def level (m : Nat) : Tm [] (A (m+2)) :=
  let a := A m
  lam (lam (app (lifted a a) (lam
    (app (app (var now) (var (old (old now)))) (var (old now))))))

theorem levelDen (m : Nat) (f : El (A (m+1))) (x : El (A m)) :
    (level m).den () f x = product (A m) (fun n => iterate n f x) := by
  exact liftedDen (A m) (A m) (g:=[A m,A (m+1)]) (x,f,()) (fun n => n f x)

theorem levelWidth (m : Nat) : (level m).width ≤ m+4 := by
  have h := liftedWidth (A m) (A m) (g:=[A m,A m ⇒ₜ A m]) (Nat.le_refl _)
  rw [depthA] at h
  simp only [level,Tm.width,depth,numDepth,depthA]
  simp only [Nat.max_le]
  repeat' first | apply And.intro | assumption | omega

def applyDown : (m : Nat) → Tm [] (A (m+2)) → Tm [] o
  | 0, f => app (app f tick) .last
  | m+1, f => applyDown m (app f (level m))

theorem applyWidth (m : Nat) (f : Tm [] (A (m+2))) :
    (applyDown m f).width ≤ max f.width (m+4) := by
  induction m with
  | zero =>
    have q : tick.width ≤ 4 := by decide
    simp only [applyDown,Tm.width,depth,depthA]
    simp only [Nat.max_le]
    repeat' first | apply And.intro | assumption | exact Nat.le_max_left _ _ | omega
  | succ m ih =>
    have z := ih (app f (level m))
    have w := levelWidth m
    rw [applyDown]
    simp only [Tm.width,depth,depthA] at z
    apply Nat.le_trans z
    simp only [Nat.max_le]
    repeat' first | apply And.intro | exact Nat.le_max_left _ _ | omega

def ladder (m : Nat) := applyDown m (level m)

theorem ladderWidth (m : Nat) : (ladder m).width ≤ m+4 :=
  Nat.le_trans (applyWidth m (level m)) (Nat.max_le.mpr ⟨levelWidth m,Nat.le_refl _⟩)

theorem lower (m : Nat) (full : Bool) :
    Tree.Below ((ladder m).den ()) (block (m+4) full) :=
  readback _ (ladderWidth m) full

end Aperture.Arrow.Pure

#print axioms Aperture.Arrow.Pure.lower
