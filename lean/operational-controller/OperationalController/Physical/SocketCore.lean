import OperationalController.Physical.JointSuffix
import PaidScripts.Graph.Boundary
import OperationalCommon.WOEmbedding.StockSponsorLiveWOEmbedding
/-! Exact calibrated reply intervals and physical Motor socket. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture
open Aperture.Bridge (test)
open Aperture.KB (Word before)
open Graph (Port)
variable {g d : Nat} {w : Word}

namespace Interval
variable (p : Port g d w) (e : 0 < d)

theorem legal (p : Port g d w) (e : 0 < d) (i a b : Nat) :
    Graph.Legal (Graph.index g d (w ++ [i,a,b])) := by
  rw [Graph.index_legal,Graph.follow_append p.hit]
  cases d with
  | zero => contradiction
  | succ d => rfl

def row (p : Port g d w) (e : 0 < d) (r : Nat) : Scale g where
  label a b := ⟨d,w ++ [r+1,a,b],legal p e _ _ _⟩
  exact a b m n := by
    rw [Mark.external]
    change before ((g::d::w) ++ [r+1,a,b]) ((g::d::w) ++ [r+1,m,n]) ↔ _
    rw [WOEditor.Reserve.samePrefix]
    simp [before]

def parent (p : Port g d w) : Mark g := ⟨d,w,Graph.live p.hit⟩

def child (p : Port g d w) (r : Nat) : Mark g := ⟨d,w++[r],Graph.live (p.advance r)⟩

theorem space (r : Nat) : (row p e r).Between (child p r) (parent p) := by
  intro a b
  constructor
  · rw [Mark.external]
    exact (Graph.siblings (g::d::w) r (r+1) [] [a,b] (Nat.ne_of_lt (Nat.lt_succ_self _))).mpr
      (Nat.lt_succ_self _)
  · rw [Mark.external]
    change before ((g::d::w) ++ [r+1,a,b]) (g::d::w)
    conv => arg 1; arg 2; rw [← List.append_nil (g::d::w)]
    rw [WOEditor.Reserve.samePrefix]
    rfl

theorem ordered {r t : Nat} (h : r < t) (a b m n : Nat) :
    ((row p e r).label a b).Lower ((row p e t).label m n) := by
  rw [Mark.external]
  exact (Graph.siblings (g::d::w) (r+1) (t+1) [a,b] [m,n] (by omega)).mpr (by omega)

theorem unbounded {y : Nat} (h : test Graded.Wide.literal y (parent p).code = 1) (a b : Nat) :
    test Graded.Wide.literal y ((row p e y).label a b).code = 1 :=
  Graph.Numeric.yes.mpr (Graph.jump (Graph.Numeric.yes.mp h) (Nat.lt_succ_self y)
    [a,b] (legal p e _ _ _))

#print axioms row
#print axioms space
#print axioms ordered
#print axioms unbounded
end Interval
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Motor
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks Covered)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture
open WOEditor.Machine (Hit site)
variable {g k d j : Nat} {s : Source k} {x : Motor s}

def framePort {K : Nat} {z : WOEditor.Machine.Frame g d}
    (v : Hit K z) (a : site z = some j) : Graph.Port K d z.word := by
  unfold Hit at v
  unfold site at a
  generalize z.raw = b at v a
  cases b with
  | blocked => contradiction
  | run f l =>
    cases l with
    | nil => contradiction
    | cons op l =>
      cases op <;> try contradiction
      exact ⟨_,_,_,v⟩

theorem hit {z : WOEditor.Machine.SampleOf s.reader} (h : Covered s (.reader z)) :
    Hit (k-2) z.core := by cases h; assumption

def port (x : Motor s) (a : asks x.val = some j) :
    Graph.Port (k-2) x.mark.width x.mark.history := by
  obtain ⟨z,b⟩ := x
  cases z with
  | reader t => exact framePort (hit b.1) a
  | work => contradiction

theorem rawAnswer {u t : WOEditor.Direct.Terminal.State s} (a : asks u = some j)
    (r : Nat) (e : physical s (fun _ => r) u = some t) :
    slot t = slot u ∧ word t = word u ++ [r] := by
  cases u with
  | work => contradiction
  | reader z =>
    obtain ⟨⟨f,c,w⟩,u⟩ := z
    cases f with
    | blocked => contradiction
    | run v l =>
      cases l with
      | nil => contradiction
      | cons op l =>
        cases op <;> try contradiction
        cases e
        exact ⟨rfl,rfl⟩

theorem labels {m n : Mark g} (h : m.width = n.width) (e : m.history = n.history) : m = n := by
  cases m; cases n; cases h; cases e; rfl

theorem child (a : asks x.val = some j) (r : Nat) :
    Interval.child (x.port a) r = (x.answer a r).mark := by
  obtain ⟨l,h⟩ := rawAnswer a r (answered a (fun _ => r))
  exact labels l.symm h.symm

def batch (x : Motor s) (a : asks x.val = some j) (r : Nat) :=
  Interval.row (x.port a) (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.reserve) r

theorem interval (a : asks x.val = some j) (r : Nat) :
    (x.batch a r).Between (x.answer a r).mark x.mark := by
  rw [← child]
  exact Interval.space (x.port a) (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.reserve) r

theorem cofinal (a : asks x.val = some j) {y : Nat}
    (e : Bridge.test Graded.Wide.literal y x.mark.code = 1) (b c : Nat) :
    Bridge.test Graded.Wide.literal y ((x.batch a y).label b c).code = 1 :=
  Interval.unbounded (x.port a) (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.reserve) e b c

#print axioms child
#print axioms interval
#print axioms cofinal
end StockSponsor.Live.Gentzen.Motor

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
variable {g k r j : Nat} {a b : Mark g} {s : Source k} {x : Motor s}

def Socket (a : Mark g) (r : Nat) (b : Mark g) :=
  0 < a.width ∧ ∃ p : Graph.Port g a.width a.history, Interval.child p r = b

namespace Socket

theorem fromMotor (h : asks x.val = some j) (r : Nat) :
    Socket x.mark r (x.answer h r).mark :=
  ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) x.reserve,x.port h,Motor.child h r⟩

def scale (v : Socket a r b) : Scale g where
  label c d := ⟨a.width,a.history ++ [r+1,c,d],by
    obtain ⟨p,_⟩ := v.2
    exact Interval.legal p v.1 _ _ _⟩
  exact c d m n := by
    obtain ⟨p,_⟩ := v.2
    exact (Interval.row p v.1 r).exact c d m n

theorem span (v : Socket a r b) : v.scale.Between b a := by
  obtain ⟨p,rfl⟩ := v.2
  exact Interval.space p v.1 r

def funds (v : Socket a r b) : Range g b := ⟨v.scale,fun m n => (v.span m n).1⟩

theorem starts (v : Socket a r b) (m n : Nat) : (v.funds.scale.label m n).Lower a :=
  (v.span m n).2

theorem increasing {t : Nat} {c : Mark g} (v : Socket a r b) (w : Socket a t c)
    (e : r < t) (l n m d : Nat) :
    (v.scale.label l n).Lower (w.scale.label m d) := by
  obtain ⟨p,_⟩ := v.2
  exact Interval.ordered p v.1 e l n m d

theorem cofinal {y : Nat} (v : Socket a y b) (m n : Nat)
    (h : Bridge.test Graded.Wide.literal y a.code = 1) :
    Bridge.test Graded.Wide.literal y (v.scale.label m n).code = 1 := by
  obtain ⟨p,_⟩ := v.2
  exact Interval.unbounded p v.1 h m n

end Socket

def RoomFor {E : Type} (e : Entry g E) :=
  match e.reply with
  | none => True
  | some (_,r) => Socket e.src r e.dst

#print axioms Socket.fromMotor
#print axioms Socket.span
#print axioms Socket.cofinal
end StockSponsor.Live.Gentzen
