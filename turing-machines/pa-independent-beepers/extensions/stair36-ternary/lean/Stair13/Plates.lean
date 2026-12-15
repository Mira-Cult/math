import Stair13.Orbit

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def bookPair (side : Bool) (x : Fin 6) : Fin 3 × Fin 3 :=
 match side,x.val with
 | false, 1 => (1,0)
 | false, 2 => (1,2)
 | false, 3 => (2,2)
 | false, 4 => (2,0)
 | false, 5 => (1,1)
 | true, 1 => (1,1)
 | true, 2 => (2,0)
 | true, 3 => (1,2)
 | true, 4 => (1,0)
 | true, 5 => (2,1)
 | _, _ => (0,0)

def book (side : Bool) (x : Fin 6) (i : Fin 2) : Fin 3 :=
  if i.val = 0 then (bookPair side x).1 else (bookPair side x).2

abbrev NativeConfig := Config 13 3 Int

structure Plate where
  q : Fin 13
  h : Int
  ink : Fin 6 → Fin 3

def embedRole (q : Fin 7) : Fin 13 := Fin.ofNat 13 q.val

def layout (side : Bool) (l b r : Fin 6) (k : Fin 6) : Fin 3 :=
  match k.val with
  | 0 => book true l 0
  | 1 => book true l 1
  | 2 => book side b 0
  | 3 => book side b 1
  | 4 => book false r 0
  | _ => book false r 1

def inputPlate (q : Fin 7) (b l r : Fin 6) : Plate :=
  ⟨embedRole q,2+port q,layout (leftBookSide q) l b r⟩

def outputPlate (a : Arm 7 6 LR) (s : Fin 7) (l r : Fin 6) : Plate :=
  ⟨embedRole s, (if a.move = .left then 0 else 4)+port s,
    layout (decide (a.move = .right)) l a.write r⟩

def plateKey (p : Plate) : Fin 13 × Int × List (Fin 3) :=
  (p.q,p.h,List.ofFn p.ink)

def plateIndex (h : Int) : Fin 6 := Fin.ofNat 6 h.toNat

def plateStep (p : Plate) : Option (Plate × Bool) :=
  if 0 ≤ p.h ∧ p.h < 6 then
    match nativeTable p.q (p.ink (plateIndex p.h)) with
    | none => none
    | some arm =>
      match arm.next with
      | none => none
      | some s => some (⟨s, Geometry.line.move arm.move p.h,
          fun k => if k = plateIndex p.h then arm.write else p.ink k⟩,arm.marked)
  else none

def plateRun : Nat → Plate → Option (Plate × List Bool)
  | 0, p => some (p,[])
  | n+1, p => do
    let (next,mark) ← plateStep p
    let (e,ms) ← plateRun n next
    pure (e,mark::ms)

def goodFlight (a : Arm 7 6 LR) (s : Fin 7) (q : Fin 7)
    (b l r : Fin 6) (n : Nat) : Bool :=
  match plateRun n (inputPlate q b l r) with
  | none => false
  | some (final,bs) => decide (plateKey final = plateKey (outputPlate a s l r) ∧
      bs = a.marked :: List.replicate (n-1) false)

def pickFlight (q : Fin 7) (b l r : Fin 6) : Option Nat := do
  let a ← splitTable q b
  let s ← a.next
  [1,2,3,4].find? (goodFlight a s q b l r)

def checkLocal (q : Fin 7) (b l r : Fin 6) : Bool :=
  if (words q b l).any (fun w => w.a == r) then (pickFlight q b l r).isSome else true

def checkLocalRole (q : Fin 7) : Bool :=
  (List.finRange 6).all fun b => (List.finRange 6).all fun l =>
    (List.finRange 6).all fun r => checkLocal q b l r

theorem allLocal : ∀ q : Fin 7, checkLocalRole q = true := by decide

theorem selectedFlight {q : Fin 7} {b l : Fin 6} {r : Tri}
    (vr : r ∈ words q b l) {a : Arm 7 6 LR} {s : Fin 7}
    (ha : splitTable q b = some a) (hs : a.next = some s) :
    ∃ n, pickFlight q b l r.a = some n ∧ 1 ≤ n ∧ n ≤ 4 ∧
      goodFlight a s q b l r.a n = true := by
  have p1 := List.all_eq_true.mp (allLocal q) b (List.mem_finRange b)
  have p2 := List.all_eq_true.mp p1 l (List.mem_finRange l)
  have h := List.all_eq_true.mp p2 r.a (List.mem_finRange r.a)
  have r0 : (words q b l).any (fun w => w.a == r.a) = true :=
    List.any_eq_true.mpr ⟨r,vr,beq_self_eq_true _⟩
  simp only [checkLocal,r0,if_true] at h
  cases ho : pickFlight q b l r.a with
  | none => simp [ho] at h
  | some n =>
    have hn : ([1,2,3,4].find? (goodFlight a s q b l r.a)) = some n := by
      simpa [pickFlight,ha,hs] using ho
    have mem := List.mem_of_find?_eq_some hn
    have good := List.find?_some hn
    simp at mem
    rcases mem with e|e|e|e <;> subst n <;> exact ⟨_,rfl,by decide,by decide,good⟩

theorem plateKey_inj {a b : Plate} (h : plateKey a = plateKey b) : a = b := by
  have e := congrArg Prod.fst h
  have f := congrArg (fun y => y.2.1) h
  have g := congrArg (fun y => y.2.2) h
  have fg : a.ink = b.ink := by
    funext i
    have h0 := congrArg (fun w : List (Fin 3) => w[i.val]?) g
    simpa only [plateKey,List.getElem?_ofFn,Fin.is_lt,dite_true,Option.some.injEq] using h0
  cases a
  cases b
  simp only [plateKey] at e f
  cases e
  cases f
  cases fg
  rfl

theorem goodFlight_exact {a : Arm 7 6 LR} {s q : Fin 7} {b l r : Fin 6} {n : Nat}
    (h : goodFlight a s q b l r n = true) :
    plateRun n (inputPlate q b l r) =
      some (outputPlate a s l r,a.marked :: List.replicate (n-1) false) := by
  cases e : plateRun n (inputPlate q b l r) with
  | none => simp [goodFlight,e] at h
  | some p =>
    obtain ⟨c,bs⟩ := p
    have h' : plateKey c = plateKey (outputPlate a s l r) ∧
        bs = a.marked :: List.replicate (n-1) false := by
      apply of_decide_eq_true
      simpa only [goodFlight,e] using h
    rw [plateKey_inj h'.1,h'.2]

end Stair13
