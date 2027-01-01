import GradedClocks.Realization.RawRuntime

/-! Logical relations for explicit-ρ erasure. Administrative work runs
against the actual continuation stack. Only ask consumes a visible reply.
There is no blocked constructor. A separate invariant checks the marker
on reachable empty stacks (ApertureTierDelivery). -/
namespace Aperture.Graded.Realize
open Aperture.Graded.Raw
open Aperture.Pure (T Sees Head church)
variable {gM d : Nat} {b : Body gM d}

abbrev Shows (b : Body gM d) : Config gM d → Tree Nat → Prop :=
  ParametricRealize.Shows (ParametricRealize.rawModeRuntime b).toRuntime

namespace Shows
theorem done {x : Value gM d} : Shows b (.run x []) .leaf :=
  ParametricRealize.Shows.done
theorem privateStep {x : Value gM d} {k : List (Instr gM d)} {op : Instr gM d} {t : Tree Nat}
    (hidden : visible op=false) (h : Shows b (step (rules b) x k 0 op) t) :
    Shows b (.run x (op::k)) t :=
  ParametricRealize.Shows.privateStep (by cases op <;> exact hidden) h
theorem ask {x : Value gM d} {k : List (Instr gM d)} {f : Value gM d} {u : Nat→Tree Nat}
    (h : ∀ n, Shows b (step (rules b) x k n (.ask f)) (u n)) :
    Shows b (.run x (.ask f::k)) (.node u) :=
  ParametricRealize.Shows.ask h
abbrev rec {gM d : Nat} {b : Body gM d} := @ParametricRealize.Shows.rec (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
abbrev recOn {gM d : Nat} {b : Body gM d} := @ParametricRealize.Shows.recOn (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
abbrev casesOn {gM d : Nat} {b : Body gM d} := @ParametricRealize.Shows.casesOn (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
end Shows

abbrev Demand (gM d : Nat) := T → Value gM d → Prop

def Admin (b : Body gM d) (x : Value gM d) (op : Instr gM d) (Q : Value gM d → Prop) :=
  ∀ k t, (∀ y, Q y → Shows b (.run y k) t) → Shows b (.run x (op::k)) t

def Arr (b : Body gM d) (A B : Demand gM d) : Demand gM d :=
  fun m f => ∀ n x, A n x → Admin b x (.call f) (B (.app m n))

def All {α : Type} (b : Body gM d) (A : α → Demand gM d) : Demand gM d :=
  fun m f => ∀ i, Admin b f .opening (A i m)

def At (c : Nat) (i : Nat) (A : Demand gM d) : Demand gM d :=
  fun m f => ∃ v, atom f = some (c,i,v) ∧ A m v

def Maps (m : Link) (r : Bool) (h : Nat) (A B : Demand gM d) :=
  ∀ t x, A t x → B t (.guard h m r x)

variable {m : Link} {r : Bool} {h i j : Nat} {A B C D : Demand gM d} {c : Nat}

theorem atomMap (e : m.get r c i = some j) (pin : c ≠ 0 → m.get r (c-1) 0 = some 0) :
    Maps m r h (At c i A) (At c j A) := by
  first | (apply Aperture.Graded.ParametricRealize.atomMap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.atomMap <;> assumption)

theorem arrMap (contr : Maps m (!r) h C A) (cov : Maps m r h B D) :
    Maps m r (h+1) (Arr b A B) (Arr b C D) := by
  first | (apply Aperture.Graded.ParametricRealize.arrMap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.arrMap <;> assumption)

theorem allMap {α : Type} {F G : α → Demand gM d}
    (child : ∀ i, Maps (.lift none m) r h (F i) (G i)) :
    Maps m r (h+1) (All b F) (All b G) := by
  first | (apply Aperture.Graded.ParametricRealize.allMap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.allMap <;> assumption)

-- Use agreement on all ports so the same proof covers reverse identity
-- and the lift of identity under each paired opening.
def Identity (m : Link) := ∀ r c i, m.get r c i = some i
def Wraps (h : Nat) (A : Demand gM d) :=
  ∀ {n m r}, h ≤ n → Identity m → Maps m r n A A

theorem atomWrap : Wraps 0 (At c i A) := by
  first | (apply Aperture.Graded.ParametricRealize.atomWrap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.atomWrap <;> assumption)

theorem arrWrap (a : Wraps i A) (g : Wraps j B) :
    Wraps (max i j + 1) (Arr b A B) := by
  first | (apply Aperture.Graded.ParametricRealize.arrWrap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.arrWrap <;> assumption)

theorem allWrap {α : Type} {F : α → Demand gM d} (child : ∀ i, Wraps h (F i)) :
    Wraps (h+1) (All b F) := by
  first | (apply Aperture.Graded.ParametricRealize.allWrap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.allWrap <;> assumption)

theorem selfWrap (a : Wraps h A) (le : h ≤ d) {t x} (f : A t x) : A t (wrap d x) := by
  first | (apply Aperture.Graded.ParametricRealize.selfWrap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.selfWrap <;> assumption)

end Aperture.Graded.Realize

namespace Aperture.Graded.Realize
open Aperture.Graded.Raw
open Aperture.Pure (T Sees Head church power plug sub subPower extend dropShift)
variable {gM d : Nat} {b : Body gM d} {A B : Demand gM d}

def Closed (A : Demand gM d) := ∀ {m n x}, Head m n → A n x → A m x

theorem arrClosed (h : Closed B) : Closed (Arr b A B) := by
  first | (apply Aperture.Graded.ParametricRealize.arrClosed (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.arrClosed <;> assumption)

theorem allClosed {α : Type} {F : α → Demand gM d} (h : ∀ i, Closed (F i)) :
    Closed (All b F) := by
  first | (apply Aperture.Graded.ParametricRealize.allClosed (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.allClosed <;> assumption)

theorem atClosed {c i} (a : Closed A) : Closed (At c i A) := by
  first | (apply Aperture.Graded.ParametricRealize.atClosed (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.atClosed <;> assumption)

abbrev Slot (gM d : Nat) := ParametricRealize.Slot (Body gM d) gM

namespace Slot
abbrev mk {gM d : Nat} := @ParametricRealize.Slot.mk (Body gM d) gM
abbrev pred {gM d : Nat}  (s : Slot gM d) := ParametricRealize.Slot.pred s
abbrev closed {gM d : Nat}  (s : Slot gM d) := @ParametricRealize.Slot.closed (Body gM d) gM s
noncomputable abbrev rec {gM d : Nat} := @ParametricRealize.Slot.rec (Body gM d) gM
noncomputable abbrev recOn {gM d : Nat} := @ParametricRealize.Slot.recOn (Body gM d) gM
noncomputable abbrev casesOn {gM d : Nat} := @ParametricRealize.Slot.casesOn (Body gM d) gM
end Slot

def X (s : Slot gM d) := At 0 0 s.pred
def Num (b : Body gM d) := All b (fun s => Arr b (Arr b (X s) (X s)) (Arr b (X s) (X s)))

theorem numWrap : Wraps 3 (Num b) := by
  first | (apply Aperture.Graded.ParametricRealize.numWrap (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.numWrap <;> assumption)

theorem numClosed : Closed (Num b) := by
  first | (apply Aperture.Graded.ParametricRealize.numClosed (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.numClosed <;> assumption)

theorem iter {s : Slot gM d} {f x g v} (hg : Arr b (X s) (X s) f g) (hv : X s x v)
    (n : Nat) (le : 1 ≤ d) : Admin b v (.loop n g) (X s (power f x n)) := by
  first | (apply Aperture.Graded.ParametricRealize.iter (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.iter <;> assumption)

theorem numOK (le : 3 ≤ d) (n) : Num b (church n) (.num n true) := by
  first | (apply Aperture.Graded.ParametricRealize.numOK (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.numOK <;> assumption)

def Payload (b : Body gM d) : Demand gM d := fun m x => ∀ t, Sees m t →
  (x = .endMark ∧ t = .leaf) ∨
  ∃ f u, x = .gate f ∧ t = .node u ∧ ∀ n,
    Shows b (.run (wrap d (.num n true)) [.call (wrap d f),.observe]) (u n)

def Ground (b : Body gM d) := At 0 0 (Payload b)

theorem payloadClosed : Closed (Payload b) := by
  first | (apply Aperture.Graded.ParametricRealize.payloadClosed (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.payloadClosed <;> assumption)

theorem observe {m x t} (h : Ground b m x) (e : Sees m t) :
    Shows b (.run x [.observe]) t := by
  first | (apply Aperture.Graded.ParametricRealize.observe (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.observe <;> assumption)

theorem terminal : Ground b .z .dot := by
  first | (apply Aperture.Graded.ParametricRealize.terminal (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.terminal <;> assumption)

theorem gate (le : 4 ≤ d) {m f} (hf : Arr b (Num b) (Ground b) m f) :
    Ground b (.q m) (.tag 0 0 (.gate f)) := by
  first | (apply Aperture.Graded.ParametricRealize.gate (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.gate <;> assumption)

end Aperture.Graded.Realize

namespace Aperture.Graded.Realize
open Aperture.Graded.Raw
open Aperture.Pure (T)
variable {gM d i j : Nat} {b : Body gM d} {A B : Demand gM d} {p q : (Prog gM)}
  {m n : T} {l : List (Value gM d)}

-- Child annotations receive the parent's remaining depth minus one,
-- possibly more than the child's own height. Never restart a child
-- with a newly minimized annotation.
def Builds (b : Body gM d) (l : List (Value gM d)) (p : (Prog gM)) (Q : Value gM d → Prop) :=
  ∀ (a : Nat) (h : p.height ≤ a) (w : p.width ≤ d) x,
    Admin b x (.build ⟨a,p,h,w⟩ l) Q

/-- A raw program can carry either bind mode; their erased syntax is the same. -/
def modeOfRaw {g : Nat} : Prog g → ParametricRealize.ModeProg g
  | .var i => .var i
  | .bind p => .lam (modeOfRaw p)
  | .feed p q => .feed (modeOfRaw p) (modeOfRaw q)
  | .seal p w => .seal (modeOfRaw p) w
  | .replay p => .replay (modeOfRaw p)

@[simp] theorem modeOfRawRaw {g : Nat} (p : Prog g) : (modeOfRaw p).raw=p := by
  induction p <;> simp [modeOfRaw,ParametricRealize.ModeProg.raw, *]

theorem buildsModeIff {mode : ParametricRealize.ModeProg gM} {Q : Value gM d→Prop} :
    ParametricRealize.Mode.Builds (ParametricRealize.rawModeRuntime b) l mode Q ↔
      Builds b l mode.raw Q := by
  constructor
  · intro h a hp w x
    exact h ⟨a,mode.raw,hp,w⟩ rfl x
  · intro h plan e x
    obtain ⟨a,p,hp,w⟩:=plan
    change p=mode.raw at e
    subst p
    exact h a hp w x

theorem buildsToMode {p : Prog gM} {mode : ParametricRealize.ModeProg gM}
    {Q : Value gM d→Prop} (h : Builds b l p Q) (e : mode.raw=p) :
    ParametricRealize.Mode.Builds (ParametricRealize.rawModeRuntime b) l mode Q :=
  buildsModeIff.mpr (e.symm ▸ h)

theorem buildsFromMode {p : Prog gM} {mode : ParametricRealize.ModeProg gM}
    {Q : Value gM d→Prop}
    (h : ParametricRealize.Mode.Builds (ParametricRealize.rawModeRuntime b) l mode Q)
    (e : mode.raw=p) : Builds b l p Q := e ▸ buildsModeIff.mp h

theorem variableOK {Q : Value gM d → Prop} {y} (e : l[i]? = some y) (g : Q y) :
    Builds b l (.var i) Q := by
  exact buildsModeIff.mp (ParametricRealize.Mode.variableOK (b:=ParametricRealize.rawModeRuntime b) e g)

theorem lamOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j + 1 ≤ d)
    (body : ∀ u y, A u y → Builds b (y::l) p (B (.app m u))) :
    Builds b l (.bind p) (Arr b A B m) := by
  apply buildsFromMode (mode:=.lam (modeOfRaw p))
  · exact ParametricRealize.Mode.lamOK wa wb size (fun u y hy=>buildsToMode (body u y hy) (modeOfRawRaw p))
  · simp [ParametricRealize.ModeProg.raw]

theorem feedOK (wa : Wraps i A) (wb : Wraps j B) (size : max i j + 1 ≤ d)
    (f : Builds b l p (Arr b A B m)) (g : Builds b l q (A n)) :
    Builds b l (.feed p q) (B (.app m n)) := by
  apply buildsFromMode (mode:=.feed (modeOfRaw p) (modeOfRaw q))
  · exact ParametricRealize.Mode.feedOK wa wb size (buildsToMode f (modeOfRawRaw p)) (buildsToMode g (modeOfRawRaw q))
  · simp [ParametricRealize.ModeProg.raw]

def raised (d : Nat) (l : List (Value gM d)) := l.map (Box.guard d (.shift 1) false)

theorem genOK {α : Type} {F : α → Demand gM d}
    (wF : ∀ a, Wraps i (F a)) (size : i+1 ≤ d)
    (body : ∀ a, Builds b (raised d l) p (F a m)) :
    Builds b l (.bind p) (All b F m) := by
  apply buildsFromMode (mode:=.gen (modeOfRaw p))
  · exact ParametricRealize.Mode.genOK wF size (fun a=>buildsToMode (body a) (modeOfRawRaw p))
  · simp [ParametricRealize.ModeProg.raw]

theorem zOK (e : l[i]? = some (wrap d .dot)) :
    Builds b l (.var i) (Ground b .z) := by
  exact buildsModeIff.mp (ParametricRealize.Mode.zOK (b:=ParametricRealize.rawModeRuntime b) e)

theorem qOK (size : 5 ≤ d) (e : l[i]? = some (wrap d .dot))
    (arg : Builds b l p (Arr b (Num b) (Ground b) m)) :
    Builds b l (.feed (.var i) p) (Ground b (.q m)) := by
  apply buildsFromMode (mode:=.feed (.var i) (modeOfRaw p))
  · exact ParametricRealize.Mode.qOK size e (buildsToMode arg (modeOfRawRaw p))
  · simp [ParametricRealize.ModeProg.raw]

def Root (b : Body gM d) (m : T) := Builds b [wrap d .dot] b.p (Ground b m)

theorem launch {t} (h : Root b m) (obs : Pure.Sees m t) : Shows b start t := by
  exact ParametricRealize.Mode.launch (b:=ParametricRealize.rawModeRuntime b)
    (buildsToMode h (modeOfRawRaw b.p)) (by change b.p=(modeOfRaw b.p).raw; simp) obs

end Aperture.Graded.Realize

namespace Aperture.Graded.Realize
open Aperture.Graded.Raw
variable {gM d i j z : Nat} {b : Body gM d} {A B C D : Demand gM d} {w u : (Wire gM)} {r : Bool} {c : Nat}

def Through (b : Body gM d) (w : (Wire gM)) (z : Nat) (r : Bool) (A B : Demand gM d) :=
  ∀ (n : Nat) (h : w.height ≤ n) t x, A t x →
    Admin b x (.wire ⟨n,w,h⟩ z r) (B t)

def Both (b : Body gM d) (w : (Wire gM)) (z : Nat) (A B : Demand gM d) :=
  Through b w z false A B ∧ Through b w z true B A

theorem blank (g : Maps (gap z) (!r) d A B) : Through b .blank z r A B := by
  first | (apply Aperture.Graded.ParametricRealize.blank (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.blank <;> assumption)

def Saved (A : Demand gM d) : Demand gM d := fun t x => saved x = true ∧ A t x

def pin (c : Nat) (z : Nat) :=
  if c != 0 then Link.lift (some (c-1)) (.shift (z-1)) else Link.shift z

theorem hitOK (hc : c ≤ gM) (depth : c ≠ 0 → z ≠ 0)
    (forward : Maps (pin c z) false d A B) (reverse : Maps (pin c z) true d B A) :
    Both b (.hit ⟨c,Nat.lt_succ_of_le hc⟩) z (At c z (Saved A)) B := by
  first | (apply Aperture.Graded.ParametricRealize.hitOK (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.hitOK <;> assumption)

def Stable (d : Nat) (A : Demand gM d) := ∀ t x, A t x → A t (wrap d x)

theorem stable (w : Wraps i A) (h : i ≤ d) : Stable d A := by
  first | (apply Aperture.Graded.ParametricRealize.stable (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.stable <;> assumption)

theorem arrow (f : Through b w z (!r) C A) (g : Through b u z r B D)
    (src : Stable d (Arr b A B)) (dst : Stable d (Arr b C D)) :
    Through b (.arr w u) z r (Arr b A B) (Arr b C D) := by
  first | (apply Aperture.Graded.ParametricRealize.arrow (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.arrow <;> assumption)

theorem paired {α : Type} {F G : α → Demand gM d}
    (child : ∀ a, Through b w (z+1) r (F a) (G a))
    (src : Stable d (All b F)) (dst : Stable d (All b G)) :
    Through b (.pair w) z r (All b F) (All b G) := by
  first | (apply Aperture.Graded.ParametricRealize.paired (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.paired <;> assumption)

theorem openOK {α : Type} {F : α → Demand gM d} {l p t}
    (src : Stable d (All b F)) (f : Builds b l p (All b F t)) (a : α)
    (g : Through b w 0 false (F a) B) :
    Builds b l (.seal p w) (B t) := by
  apply buildsFromMode (mode:=.seal (modeOfRaw p) w)
  · exact ParametricRealize.Mode.openOK src (buildsToMode f (modeOfRawRaw p)) a g
  · simp [ParametricRealize.ModeProg.raw]

theorem replayOK {α : Type} {F : α → Demand gM d} {l p t}
    (src : Stable d (All b F)) (f : Builds b l p (All b F t)) (a : α)
    (g : Maps (gap 1) true d (F a) B) :
    Builds b l (.replay p) (B t) := by
  apply buildsFromMode (mode:=.replay (modeOfRaw p))
  · exact ParametricRealize.Mode.replayOK src (buildsToMode f (modeOfRawRaw p)) a g
  · simp [ParametricRealize.ModeProg.raw]

end Aperture.Graded.Realize

namespace Aperture.Graded.Realize
open Aperture.Graded.Raw
open Aperture.Tier.Factor (Cut cut)
variable {gM d i j k l z : Nat} {b : Body gM d} {A B C D : Demand gM d} {w u : Cut} {c : Nat}

abbrev Cast (b : Body gM d) (z : Nat) (w : Cut)
    (i j : Nat) (A B : Demand gM d) : Prop :=
  ParametricRealize.Cast (ParametricRealize.rawModeRuntime b).toRuntime z w i j A B

namespace Cast
abbrev mk {gM d : Nat} {b : Body gM d} := @ParametricRealize.Cast.mk (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
abbrev src {gM d : Nat} {b : Body gM d} {z : Nat} {w : Cut} {i j : Nat} {A B : Demand gM d} (s : Cast b z w i j A B) := @ParametricRealize.Cast.src (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime z w i j A B s
abbrev dst {gM d : Nat} {b : Body gM d} {z : Nat} {w : Cut} {i j : Nat} {A B : Demand gM d} (s : Cast b z w i j A B) := @ParametricRealize.Cast.dst (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime z w i j A B s
abbrev moves {gM d : Nat} {b : Body gM d} {z : Nat} {w : Cut} {i j : Nat} {A B : Demand gM d} (s : Cast b z w i j A B) := @ParametricRealize.Cast.moves (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime z w i j A B s
noncomputable abbrev rec {gM d : Nat} {b : Body gM d} := @ParametricRealize.Cast.rec (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
noncomputable abbrev recOn {gM d : Nat} {b : Body gM d} := @ParametricRealize.Cast.recOn (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
noncomputable abbrev casesOn {gM d : Nat} {b : Body gM d} := @ParametricRealize.Cast.casesOn (Body gM d) gM d (ParametricRealize.rawModeRuntime b).toRuntime
end Cast

theorem unmarked {x y} (f : (gap z).get true c x = some y)
    (g : (gap z).get false c y = some x)
    (s : c ≠ 0 → (gap z).get true (c-1) 0 = some 0)
    (t : c ≠ 0 → (gap z).get false (c-1) 0 = some 0) :
    Cast b z .blank 0 0 (At c x A) (At c y A) := by
  first | (apply Aperture.Graded.ParametricRealize.unmarked (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.unmarked <;> assumption)

theorem marked (depth : c ≠ 0 → z ≠ 0) (wB : Wraps j B)
    (f : j ≤ d → Maps (pin c z) false d A B)
    (g : j ≤ d → Maps (pin c z) true d B A) :
    Cast b z (.hit c) 0 j (At c z (Saved A)) B := by
  first | (apply Aperture.Graded.ParametricRealize.marked (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.marked <;> assumption)

theorem Cast.arr (f : Cast b z w i j A B) (g : Cast b z u k l C D) :
    Cast b z (.arr w u) (max i k + 1) (max j l + 1) (Arr b A C) (Arr b B D) := by
  first | (apply Aperture.Graded.ParametricRealize.Cast.arr (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.Cast.arr <;> assumption)

theorem Cast.all {α : Type} {F G : α → Demand gM d}
    (a : ∀ t, Cast b (z+1) w i j (F t) (G t)) :
    Cast b z (.all w) (i+1) (j+1) (All b F) (All b G) := by
  first | (apply Aperture.Graded.ParametricRealize.Cast.all (b:=(Aperture.Graded.ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply Aperture.Graded.ParametricRealize.Cast.all <;> assumption)

end Aperture.Graded.Realize
