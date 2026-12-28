import GradedClocks.Internal.ApertureGradedSafe

/-! Reify a finite-grade deterministic program inside its fixed clock.
A private control depends only on the current instruction and pool. -/
namespace Aperture.Graded.Raw

variable {gMax : Nat}

inductive Wire (gMax : Nat) where
  | blank
  | hit (color : Fin (gMax+1))
  | arr (u v : (Wire gMax))
  | pair (u : (Wire gMax))

inductive Prog (gMax : Nat) where
  | var (i : Nat)
  | bind (p : (Prog gMax))
  | feed (p q : (Prog gMax))
  | seal (p : (Prog gMax)) (u : (Wire gMax))
  | replay (p : (Prog gMax))

def Wire.height : (Wire gMax) → Nat
  | .blank | .hit _ => 0
  | .arr u v => max u.height v.height + 1
  | .pair u => u.height + 1

def Prog.height : (Prog gMax) → Nat
  | .var _ => 0
  | .bind p | .seal p _ | .replay p => p.height + 1
  | .feed p q => max p.height q.height + 1

def Prog.width : (Prog gMax) → Nat
  | .var _ => 0
  | .bind p | .replay p => p.width
  | .feed p q => max p.width q.width
  | .seal p u => max p.width u.height

def Wire.nodes : (Wire gMax) → Nat
  | .blank | .hit _ => 1
  | .arr u v => u.nodes + v.nodes + 1
  | .pair u => u.nodes + 1

def Prog.nodes : (Prog gMax) → Nat
  | .var _ => 1
  | .bind p | .replay p => p.nodes + 1
  | .feed p q => p.nodes + q.nodes + 1
  | .seal p u => p.nodes + u.nodes + 1

theorem Wire.depthBound (w : (Wire gMax)) : w.height ≤ w.nodes := by
  induction w <;> simp [Wire.height,Wire.nodes] <;> omega

theorem Prog.historical (p : (Prog gMax)) : p.width ≤ p.nodes := by
  induction p with
  | «seal» _ u ih =>
    have := u.depthBound
    simp only [Prog.width,Prog.nodes]
    omega
  | _ => simp [Prog.width,Prog.nodes] <;> omega

structure Body (gMax d : Nat) where
  n : Nat
  p : (Prog gMax)
  size : p.height ≤ n
  fits : p.width ≤ d

structure Stencil (gMax : Nat) where
  h : Nat
  u : (Wire gMax)
  fits : u.height ≤ h

variable {d : Nat}

def annotate (p : (Prog gMax)) (ok : p.width ≤ d) : Body gMax d := ⟨p.height,p,Nat.le_refl _,ok⟩

def select : Body gMax d → Nat → Action (Body gMax d) (Stencil gMax)
  | ⟨_,.var i,_,_⟩, l => .pick (min i (l-1))
  | ⟨n,.bind p,s,w⟩, _ => .bind ⟨n-1,p,by simp [Prog.height] at s; omega,w⟩
  | ⟨n,.feed p q,s,w⟩, _ =>
    .feed ⟨n-1,p,by simp [Prog.height] at s; omega, (Nat.max_le.mp w).1⟩
          ⟨n-1,q,by simp [Prog.height] at s; omega, (Nat.max_le.mp w).2⟩
  | ⟨n,.seal p u,s,w⟩, _ =>
    .seal ⟨n-1,p,by simp [Prog.height] at s; omega, (Nat.max_le.mp w).1⟩
          ⟨d,u,(Nat.max_le.mp w).2⟩
  | ⟨n,.replay p,s,w⟩, _ => .replay ⟨n-1,p,by simp [Prog.height] at s; omega,w⟩

def decide : (Stencil gMax) → Decision (Stencil gMax)
  | ⟨_,.blank,_⟩ => .blank
  | ⟨_,.hit c,_⟩ => .hit c.val
  | ⟨h,.arr u v,s⟩ =>
    .arrow ⟨h-1,u,by simp [Wire.height] at s; omega⟩ ⟨h-1,v,by simp [Wire.height] at s; omega⟩
  | ⟨h,.pair u,s⟩ => .paired ⟨h-1,u,by simp [Wire.height] at s; omega⟩

def rules (b : Body gMax d) : Rules (Body gMax d) (Stencil gMax) :=
  ⟨d, fun _ => b, fun p l _ => select p l, fun w _ => decide w⟩

def bodyCode (b : Body gMax d) (l : Nat) := match b.p with
  | .var i => (if b.n = 0 then 1 else 5) * min i (l-1)
  | .bind _ => 1
  | .feed _ _ => 2
  | .seal _ _ => 3
  | .replay _ => 4

def wireCode (w : (Stencil gMax)) := match w.u with
  | .blank => 0
  | .hit c => if w.h = 0 then c.val + 1 else c.val + 3
  | .arr _ _ => 1
  | .pair _ => 2

def eraseA : Action (Body gMax d) (Stencil gMax) → Action Nat Nat
  | .pick i => .pick i
  | .bind p => .bind p.n
  | .feed p q => .feed p.n q.n
  | .seal p w => .seal p.n w.h
  | .replay p => .replay p.n

def eraseW : Decision (Stencil gMax) → Decision Nat
  | .blank => .blank
  | .hit c => .hit c
  | .arrow u v => .arrow u.h v.h
  | .paired u => .paired u.h

theorem bodyChoice (p : Body gMax d) (l : Nat) :
    (clock gMax d).select p.n l (bodyCode p l) = eraseA (select p l) := by
  have idx (i : Nat) : min i (l-1) % l = min i (l-1) := by
    cases l with
    | zero => simp
    | succ l => exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨n,p,s,w⟩ := p
  cases p <;> cases n <;> simp [Prog.height] at s <;>
    simp [clock, bodyCode, select, eraseA, idx]

theorem wireChoice (d : Nat) (w : (Stencil gMax)) :
    (clock gMax d).decide w.h (wireCode w) = eraseW (decide w) := by
  obtain ⟨h,u,s⟩ := w
  cases u <;> cases h <;> simp [Wire.height] at s <;>
    first | rfl | (simp [decide,wireCode,eraseW,clock,Nat.mod_eq_of_lt (Fin.isLt _)])

abbrev Value (gMax d : Nat) := Box (Body gMax d) (Stencil gMax)
abbrev Instr (gMax d : Nat) := Op (Body gMax d) (Stencil gMax)
abbrev Config (gMax d : Nat) := State (Body gMax d) (Stencil gMax)

mutual
def erase (x : Value gMax d) : V :=
  match x with
  | .dot => .dot
  | .endMark => .endMark
  | .gate f => .gate (erase f)
  | .tag c i u => .tag c i (erase u)
  | .clos p l => .clos p.n (eraseList l)
  | .arr u v z r f => .arr u.h v.h z r (erase f)
  | .pair u z r f => .pair u.h z r (erase f)
  | .num n b => .num n b
  | .iter n f => .iter n (erase f)
  | .guard h m r f => .guard h m r (erase f)

def eraseList : List (Value gMax d) → List V
  | [] => []
  | x::xs => erase x :: eraseList xs
end

theorem eraseList_map (l : List (Value gMax d)) : eraseList l = l.map erase := by
  induction l <;> simp_all [eraseList]

def instr : Instr gMax d → I
  | .launch => .launch
  | .build p l => .build p.n (l.map erase)
  | .second p l => .second p.n (l.map erase)
  | .call f => .call (erase f)
  | .opening => .opening
  | .unseal => .unseal
  | .transport h m r => .transport h m r
  | .wire u z r => .wire u.h z r
  | .loop n f => .loop n (erase f)
  | .observe => .observe
  | .ask f => .ask (erase f)

def project : Config gMax d → State Nat Nat
  | .blocked => .blocked
  | .run x k => .run (erase x) (k.map instr)

-- A private control is chosen from the current activation alone.
def control (b : Body gMax d) : Instr gMax d → Option Nat
  | .launch => some b.n
  | .build p l => some (bodyCode p l.length)
  | .wire u _ _ => some (wireCode u)
  | _ => none

theorem atomMap (x : Value gMax d) :
    atom (erase x) = (atom x).map (fun (c,i,u) => (c,i,erase u)) := by
  cases x with
  | guard h m r f =>
    simp only [erase, atom, atomMap f]
    cases atom f with
    | none => rfl
    | some a =>
      obtain ⟨c,i,u⟩ := a
      cases g : m.get r c i <;> simp [g] <;> split <;> rfl
  | _ => rfl
termination_by x

theorem savedMap (x : Value gMax d) : saved (erase x) = saved x := by cases x <;> rfl

theorem hitMap (x : Value gMax d) (z : Nat) (r : Bool) (c : Nat) (k : List (Instr gMax d)) :
    project (hit d z r c x k) = hit d z r c (erase x) (k.map instr) := by
  unfold hit
  split
  · rfl
  cases r <;> try rfl
  simp only [Bool.false_eq_true,ite_false]
  rw [show wrap d (erase x) = erase (wrap d x) from rfl, atomMap]
  cases atom (wrap d x) with
  | none => rfl
  | some a =>
    obtain ⟨b,i,u⟩ := a
    simp only [Option.map, savedMap]
    split
    · split <;> rfl
    · rfl

theorem stepMap (b : Body gMax d) (op : Instr gMax d) (x : Value gMax d) (k : List (Instr gMax d)) (a : Nat) :
    project (step (rules b) x k a op) =
    step (clock gMax d) (erase x) (k.map instr) ((control b op).getD a) (instr op) := by
  cases op with
  | build p l =>
    simp only [instr,step,control,List.length_map,Option.getD,bodyChoice,rules]
    cases select p l.length with
    | pick i =>
      simp only [eraseA,pick,List.getElem?_map]
      cases l[i]? <;> rfl
    | bind => simp [project,wrap,erase,eraseList_map,eraseA,clock]
    | _ => rfl
  | wire u z r =>
    simp only [instr,step,control,Option.getD,wireChoice,rules]
    cases decide u with
    | hit c => exact hitMap x z r c k
    | _ => rfl
  | call g =>
    cases g with
    | guard h => cases h <;> rfl
    | clos => simp [project,erase,eraseList_map,step,instr]
    | _ => rfl
  | opening =>
    cases x with
    | guard h => cases h <;> rfl
    | num _ first => cases first <;> rfl
    | clos p l => simp [step,project,erase,eraseList_map,instr,rules,clock,List.map_map,Function.comp_def]
    | _ => rfl
  | observe =>
    simp only [step,instr,show (rules b).d = d from rfl,show (clock gMax d).d = d from rfl,
      show wrap d (erase x) = erase (wrap d x) from rfl,atomMap]
    cases atom (wrap d x) with
    | none => rfl
    | some v =>
      obtain ⟨c,i,u⟩ := v
      cases c <;> cases i <;> cases u <;> rfl
  | loop n => cases n <;> rfl
  | _ => rfl

theorem pullback (b : Body gMax d) (s : Config gMax d)
    (h : Stops (clock gMax d) (project s)) : Stops (rules b) s := by
  generalize e : project s = t at h
  induction h generalizing s with
  | blocked => cases s <;> cases e; exact .blocked
  | done =>
    cases s with
    | blocked => contradiction
    | run x l =>
      cases l with
      | nil => exact .done _
      | cons => simp [project] at e
  | next _ ih =>
    cases s with
    | blocked => contradiction
    | run x l =>
      cases l with
      | nil => simp [project] at e
      | cons op k =>
        simp [project] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact .next fun a => ih _ _ (stepMap b op x k a)

theorem rawStops (p : (Prog gMax)) (ok : p.width ≤ d) : Stops (rules (annotate p ok)) start :=
  pullback _ _ (clockStops gMax d)

theorem actualReply (b : Body gMax d) (f : Value gMax d) (a : Nat) :
    (control b (.ask f)).getD a = a := rfl

end Aperture.Graded.Raw
