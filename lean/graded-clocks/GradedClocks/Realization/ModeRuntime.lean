import GradedClocks.Realization.ParametricRealize
namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
open Aperture.Pure (T)
set_option autoImplicit false

/-- Mode-aware syntax exposed by the *same* old factor compiler. A
lambda binds a value slot, a universal only raises the existing pool. -/
inductive ModeProg (g : Nat) where
  | var (i : Nat)
  | lam (p : ModeProg g)
  | gen (p : ModeProg g)
  | feed (f v : ModeProg g)
  | seal (p : ModeProg g) (w : Wire g)
  | replay (p : ModeProg g)

def ModeProg.raw {g : Nat} : ModeProg g→Prog g
  | .var i=>.var i
  | .lam p | .gen p=>.bind p.raw
  | .feed f v=>.feed f.raw v.raw
  | .seal p w=>.seal p.raw w
  | .replay p=>.replay p.raw

def modeErase {g : Nat} (r : Nat→Nat) (outside : Nat) :
    (p : Tier.Factor.P) → p.color≤g → ModeProg g
  | .var i,_=>.var (r i)
  | .lam p,h=>.lam (modeErase (Pure.liftRen r) (outside+1) p h)
  | .app f v,h=>.feed (modeErase r outside f (Nat.max_le.mp h).1)
                         (modeErase r outside v (Nat.max_le.mp h).2)
  | .z,_=>.var outside
  | .q p,h=>.feed (.var outside) (modeErase r outside p h)
  | .gen _ p,h=>.gen (modeErase r outside p h)
  | .replay p,h=>.replay (modeErase r outside p h)
  | .seal p w,h=>.seal (modeErase r outside p (Nat.max_le.mp h).1)
                         (Tier.Factor.cut w (Nat.max_le.mp h).2)
  | .skip p,h=>modeErase (r∘Nat.succ) outside p h

theorem modeEraseRaw {g : Nat} (p : Tier.Factor.P) (r : Nat→Nat) (o : Nat) (h : p.color≤g) :
    (modeErase r o p h).raw=Tier.Factor.erase r o p h := by
  induction p generalizing r o with
  | var | z => rfl
  | q p ih=>exact congrArg (Prog.feed (.var o)) (ih _ _ _)
  | lam p ih=>exact congrArg Prog.bind (ih _ _ _)
  | app f v ih ik=>simp only [modeErase,ModeProg.raw,Tier.Factor.erase]; rw [ih,ik]
  | skip p ih=>exact ih _ _ _
  | gen k p ih=>exact congrArg Prog.bind (ih _ _ _)
  | replay p ih=>exact congrArg Prog.replay (ih _ _ _)
  | «seal» p w ih=>simp only [modeErase,ModeProg.raw,Tier.Factor.erase]; rw [ih]

/-- Selection receipts refine the raw syntax by the two distinct bind
modes. The child pool lengths are specified here, not assumed for an
entire execution. -/
structure ModeRuntime (P : Type) (g d : Nat) extends Runtime P g d where
  fitsMode : P→ModeProg g→Nat→Prop
  varSel : ∀ {p i l}, fitsMode p (.var i) l → i<l→select p l 0=.pick i
  lamSel : ∀ {p a l}, fitsMode p (.lam a) l →
    ∃ c, select p l 0=.bind c ∧ fitsMode c a (l+1)
  genSel : ∀ {p a l}, fitsMode p (.gen a) l →
    ∃ c, select p l 0=.bind c ∧ fitsMode c a l
  feedSel : ∀ {p a b l}, fitsMode p (.feed a b) l →
    ∃ c e, select p l 0=.feed c e ∧ fitsMode c a l ∧ fitsMode e b l
  sealSel : ∀ {p a w l}, fitsMode p (.seal a w) l →
    ∃ (c : P) (ok : w.height≤d), select p l 0=.seal c ⟨d,w,ok⟩ ∧ fitsMode c a l
  replaySel : ∀ {p a l}, fitsMode p (.replay a) l →
    ∃ c, select p l 0=.replay c ∧ fitsMode c a l

instance {P : Type} {g d : Nat} : Coe (ModeRuntime P g d) (Runtime P g d) :=
  ⟨ModeRuntime.toRuntime⟩
namespace Mode
variable {P : Type} {g d : Nat} {b : ModeRuntime P g d}
  {l : List (Box P (Stencil g))} {p f v : ModeProg g} {i j : Nat}
  {A B : Demand P g} {m n : T}

def Builds (b : ModeRuntime P g d) (l : List (Box P (Stencil g))) (p : ModeProg g)
    (Q : Box P (Stencil g)→Prop) :=
  ∀ plan, b.fitsMode plan p l.length → ParametricRealize.Builds b.toRuntime l plan Q

theorem variableOK {Q : Box P (Stencil g) → Prop} {y}
    (e : l[i]?=some y) (h : Q y) : Builds b l (.var i) Q := by
  intro plan matchP
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  exact ParametricRealize.variableOK (b.varSel matchP lt) e h

theorem lamOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j+1≤d)
    (body : ∀ u y, A u y → Builds b (y::l) p (B (.app m u))) :
    Builds b l (.lam p) (Arr b.toRuntime A B m) := by
  intro plan matchP
  obtain ⟨c,sel,mc⟩ := b.lamSel matchP
  exact ParametricRealize.lamOK sel wa wb size fun u y h=>body u y h c mc

theorem feedOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j+1≤d)
    (hf : Builds b l f (Arr b.toRuntime A B m)) (hv : Builds b l v (A n)) :
    Builds b l (.feed f v) (B (.app m n)) := by
  intro plan matchP
  obtain ⟨c,e,sel,mc,me⟩ := b.feedSel matchP
  exact ParametricRealize.feedOK sel wa wb size (hf c mc) (hv e me)

theorem genOK {α : Type} {F : α→Demand P g} (wF : ∀ a, Wraps i (F a))
    (size : i+1≤d) (body : ∀ a, Builds b (raised d l) p (F a m)) :
    Builds b l (.gen p) (All b.toRuntime F m) := by
  intro plan matchP
  obtain ⟨c,sel,mc⟩ := b.genSel matchP
  exact ParametricRealize.genOK sel wF size fun y=>body y c (by simpa [raised] using mc)

theorem zOK (e : l[i]?=some (wrap d .dot)) : Builds b l (.var i) (Ground b.toRuntime .z) :=
  variableOK e (selfWrap (A:=Ground b.toRuntime) atomWrap (Nat.zero_le d) terminal)

theorem qOK (size : 5≤d) (e : l[i]?=some (wrap d .dot))
    (arg : Builds b l p (Arr b.toRuntime (Num b.toRuntime) (Ground b.toRuntime) m)) :
    Builds b l (.feed (.var i) p) (Ground b.toRuntime (.q m)) := by
  intro plan matchP
  obtain ⟨c,v,sel,mc,mv⟩ := b.feedSel matchP
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  exact ParametricRealize.qOK sel (b.varSel mc lt) size e (arg v mv)

theorem openOK {α : Type} {F : α→Demand P g} {w : Wire g}
    (src : Stable d (All b.toRuntime F)) (hf : Builds b l p (All b.toRuntime F m)) (a : α)
    (hb : Through b.toRuntime w 0 false (F a) B) :
    Builds b l (.seal p w) (B m) := by
  intro plan matchP
  obtain ⟨c,ok,sel,mc⟩ := b.sealSel matchP
  exact ParametricRealize.openOK sel src (hf c mc) a hb

theorem replayOK {α : Type} {F : α→Demand P g}
    (src : Stable d (All b.toRuntime F)) (hf : Builds b l p (All b.toRuntime F m)) (a : α)
    (hb : Maps (gap 1) true d (F a) B) :
    Builds b l (.replay p) (B m) := by
  intro plan matchP
  obtain ⟨c,sel,mc⟩ := b.replaySel matchP
  exact ParametricRealize.replayOK sel src (hf c mc) a hb

theorem launch {t : Tree Nat} (h : Builds b [wrap d .dot] p (Ground b.toRuntime m))
    (matchP : b.fitsMode (b.root 0) p 1) (obs : Pure.Sees m t) :
    Shows b.toRuntime start t := ParametricRealize.launch (h _ matchP) obs

end Mode
#print axioms modeEraseRaw
#print axioms Mode.launch
end Aperture.Graded.ParametricRealize
