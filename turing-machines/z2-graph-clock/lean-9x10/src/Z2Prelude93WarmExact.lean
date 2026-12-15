import Z2Prelude93Ink13Canary

namespace Z2WarmExact
open TMLib.Sparse TMLib.Stream
abbrev C (q : Nat) (h : Int) (t : Int → Nat) : Config :=
  ⟨q,h,t,.running⟩
def patch (t : Int → Nat) (h : Int) (a : Nat) : Int → Nat :=
  fun x => if x = h then a else t x
theorem patch_self (t : Int → Nat) (h : Int) : patch t h (t h) = t := by
  funext x
  by_cases e : x = h <;> simp [patch,e]

def Leg (T : Table) (c : Config) (n : Nat) (d : Config) (w : List Nat) : Prop :=
  (system T 22).advance c n = d ∧ (system T 22).wordFrom c n = w

theorem Leg.comp {T : Table} {c d e : Config} {m n : Nat} {u v : List Nat}
    (a : Leg T c m d u) (b : Leg T d n e v) : Leg T c (m+n) e (u++v) := by
  constructor
  · rw [(system T 22).advance_add,a.1,b.1]
  · rw [(system T 22).wordFrom_add,a.1,a.2,b.2]

theorem one {T : Table} {q q' a b : Nat} {h : Int} {t : Int → Nat}
    {dir : Direction} {p : Option Nat}
    (read : t h = a) (arm : T q a = some ⟨b,dir,.work q',p⟩) :
    Leg T (C q h t) 1 (C q' (dir.move h) (patch t h b)) p.toList := by
  have z : step T (C q h t) = (C q' (dir.move h) (patch t h b),p.toList) := by
    unfold step
    simp only [read,arm]
    rfl
  exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩

def atHead (d : Direction) (h : Int) (i : Nat) : Int :=
  match d with | .left => h-i | .right => h+i

theorem atHead_succ (d : Direction) (h : Int) (i : Nat) :
    d.move (atHead d h i) = atHead d h (i+1) := by
  cases d <;> simp [Direction.move,atHead] <;> omega

/-- A literal silent preserving scan. Only the rows on the traversed interval
    must exist. It does not license a hole or an event elsewhere. -/
theorem scan (T : Table) (q : Nat) (h : Int) (t : Int → Nat) (d : Direction)
    (n : Nat) (rows : ∀ i < n, let a := t (atHead d h i); T q a = some ⟨a,d,.work q,none⟩) :
    Leg T (C q h t) n (C q (atHead d h n) t) [] := by
  induction n with
  | zero => cases d <;> simp [Leg,atHead,TMLib.Stream.WordEventSystem.advance,TMLib.Stream.WordEventSystem.wordFrom]
  | succ n ih =>
    have a := ih (fun i hi => rows i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have b := one (T:=T) (h:=atHead d h n) (t:=t) rfl (rows n (Nat.lt_succ_self n))
    rw [patch_self,atHead_succ] at b
    exact a.comp b

abbrev raw := Z2Prelude93Ink13Canary.raw
example : raw 25 3 = some ⟨3,.right,.work 25,none⟩ := by decide
def tA (r : Nat) (x : Int) : Nat :=
  if x = -1 then 6 else if x = 0 then 27 else if x = 1 then 2
  else if 2 ≤ x ∧ x < (r : Int)+2 then 3 else 0
def tB (r : Nat) := patch (tA r) 0 6
def tC (r : Nat) := patch (tB r) ((r : Int)+2) 3
def tD (r : Nat) := patch (tC r) 0 27
def tE (r : Nat) := patch (tD r) ((r : Int)+3) 3
def tF (r : Nat) := patch (tE r) ((r : Int)+4) 5
def tG (r : Nat) := patch (tF r) ((r : Int)+5) 2

private theorem B_read (r : Nat) (x : Int) (h : 1 ≤ x) : tB r x = tA r x := by
  simp [tB,patch,show x ≠ 0 by omega]
private theorem C_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tC r x = tA r x := by
  simp [tC,patch,show x ≠ (r:Int)+2 by omega,B_read r x h.1]
private theorem D_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tD r x = tA r x := by
  simp [tD,patch,show x ≠ 0 by omega,C_read r x h]
private theorem F_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tF r x = tA r x := by
  simp [tF,tE,patch,show x ≠ (r:Int)+4 by omega,show x ≠ (r:Int)+3 by omega,D_read r x h]
private theorem A_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tA r x = if x = 1 then 2 else 3 := by
  by_cases e : x = 1
  · subst x; simp [tA]
  · simp [tA,e,show x ≠ -1 by omega,show x ≠ 0 by omega, show 2 ≤ x by omega,h.2]

private theorem rscanB (r : Nat) :
    Leg raw (C 25 1 (tB r)) (r+1) (C 25 ((r:Int)+2) (tB r)) [] := by
  have z := scan raw 25 1 (tB r) .right (r+1) (by
    intro i hi
    have hh : 1 ≤ atHead .right 1 i ∧ atHead .right 1 i < (r:Int)+2 := by
      simp [atHead]; omega
    simp only [B_read r _ hh.1,A_read r _ hh]
    split <;> decide)
  rw [show atHead .right 1 (r+1) = (r:Int)+2 by simp [atHead]; omega] at z
  exact z
private theorem lscanC (r : Nat) :
    Leg raw (C 1 ((r:Int)+1) (tC r)) (r+1) (C 1 0 (tC r)) [] := by
  have z := scan raw 1 ((r:Int)+1) (tC r) .left (r+1) (by
    intro i hi
    have hh : 1 ≤ atHead .left ((r:Int)+1) i ∧ atHead .left ((r:Int)+1) i < (r:Int)+2 := by
      simp [atHead]; omega
    simp only [C_read r _ hh,A_read r _ hh]
    split <;> decide)
  rw [show atHead .left ((r:Int)+1) (r+1) = 0 by simp [atHead]] at z
  exact z
private theorem rscanD (r : Nat) :
    Leg raw (C 0 1 (tD r)) (r+2) (C 0 ((r:Int)+3) (tD r)) [] := by
  have z := scan raw 0 1 (tD r) .right (r+2) (by
    intro i hi
    let x := atHead .right 1 i
    have hx : 1 ≤ x ∧ x ≤ (r:Int)+2 := by dsimp [x,atHead]; omega
    change raw 0 (tD r x) = some ⟨tD r x,.right,.work 0,none⟩
    by_cases e : x = (r:Int)+2
    · have h : tD r x = 3 := by
        simp [tD,tC,patch,e,show (r:Int)+2 ≠ 0 by omega]
      simp only [h]; decide
    · have hh : 1 ≤ x ∧ x < (r:Int)+2 := by omega
      simp only [D_read r _ hh,A_read r _ hh]
      split <;> decide)
  rw [show atHead .right 1 (r+2) = (r:Int)+3 by simp [atHead]; omega] at z
  exact z

private theorem lscanF (r : Nat) :
    Leg raw (C 1 ((r:Int)+4) (tG r)) (r+4) (C 1 0 (tG r)) [] := by
  have z := scan raw 1 ((r:Int)+4) (tG r) .left (r+4) (by
    intro i hi
    let x := atHead .left ((r:Int)+4) i
    have hx : 1 ≤ x ∧ x ≤ (r:Int)+4 := by dsimp [x,atHead]; omega
    change raw 1 (tG r x) = some ⟨tG r x,.left,.work 1,none⟩
    rw [show tG r x = tF r x by simp [tG,patch,show x ≠ (r:Int)+5 by omega]]
    by_cases e : x = (r:Int)+4
    · simp [tF,e,patch]; decide
    by_cases f : x = (r:Int)+3
    · simp [tF,tE,patch,f,show (r:Int)+3 ≠ (r:Int)+4 by omega]; decide
    by_cases g : x = (r:Int)+2
    · simp [tF,tE,tD,tC,patch,g,show (r:Int)+2 ≠ (r:Int)+4 by omega,
            show (r:Int)+2 ≠ (r:Int)+3 by omega,show (r:Int)+2 ≠ 0 by omega]; decide
    have hh : 1 ≤ x ∧ x < (r:Int)+2 := by omega
    simp only [F_read r _ hh,A_read r _ hh]
    split <;> decide)
  rw [show atHead .left ((r:Int)+4) (r+4) = 0 by simp [atHead]] at z
  exact z
private theorem one' {q q' a b : Nat} {h h' : Int} {t : Int → Nat}
    {d : Direction} {p : Option Nat}
    (rr : t h = a) (row : raw q a = some ⟨b,d,.work q',p⟩)
    (mv : d.move h = h') :
    Leg raw (C q h t) 1 (C q' h' (patch t h b)) p.toList := by
  rw [← mv]
  exact one rr row

theorem warm (r : Nat) :
    Leg raw (C 25 (-1) (tA r)) (4*r+15) (C 1 0 (tG r)) [0] := by
  have s0 : Leg raw (C 25 (-1) (tA r)) 1 (C 0 0 (tA r)) [0] := by
    have z := one' (q:=25) (q':=0) (a:=6) (b:=6) (h:= -1) (h':=0)
      (t:=tA r) (d:=.right) (p:=some 0) (by simp [tA]) (by decide) (by decide)
    have ht : patch (tA r) (-1) 6 = tA r := by
      calc
        patch (tA r) (-1) 6 = patch (tA r) (-1) (tA r (-1)) := by simp [tA]
        _ = tA r := patch_self _ _
    rw [ht] at z
    exact z
  have s1 : Leg raw (C 0 0 (tA r)) 1 (C 25 1 (tB r)) [] :=
    one' (d:=.right) (p:=none) (a:=27) (b:=6) (by simp [tA]) (by decide) (by decide)
  have s2 : Leg raw (C 25 ((r:Int)+2) (tB r)) 1 (C 1 ((r:Int)+1) (tC r)) [] :=
    one' (d:=.left) (p:=none) (a:=0) (b:=3)
      (by simp [tB,tA,patch,show (r:Int)+2 ≠ -1 by omega,show (r:Int)+2 ≠ 0 by omega,
                show (r:Int)+2 ≠ 1 by omega])
      (by decide) (by simp [Direction.move]; omega)
  have s3 : Leg raw (C 1 0 (tC r)) 1 (C 0 1 (tD r)) [] :=
    one' (d:=.right) (p:=none) (a:=6) (b:=27)
      (by simp [tC,tB,patch,show (0:Int) ≠ (r:Int)+2 by omega]) (by decide) (by decide)
  have s4 : Leg raw (C 0 ((r:Int)+3) (tD r)) 1 (C 37 ((r:Int)+4) (tE r)) [] :=
    one' (d:=.right) (p:=none) (a:=0) (b:=3)
      (by simp [tD,tC,tB,tA,patch,show (r:Int)+3 ≠ -1 by omega,
                show (r:Int)+3 ≠ 0 by omega,show (r:Int)+3 ≠ 1 by omega,
                show (r:Int)+3 ≠ (r:Int)+2 by omega,show ¬ (r:Int)+3 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega)
  have s5 : Leg raw (C 37 ((r:Int)+4) (tE r)) 1 (C 28 ((r:Int)+5) (tF r)) [] :=
    one' (d:=.right) (p:=none) (a:=0) (b:=5)
      (by simp [tE,tD,tC,tB,tA,patch,show (r:Int)+4 ≠ -1 by omega,
                show (r:Int)+4 ≠ 0 by omega,show (r:Int)+4 ≠ 1 by omega,
                show (r:Int)+4 ≠ (r:Int)+2 by omega,show (r:Int)+4 ≠ (r:Int)+3 by omega,
                show ¬ (r:Int)+4 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega)
  have s6 : Leg raw (C 28 ((r:Int)+5) (tF r)) 1 (C 1 ((r:Int)+4) (tG r)) [] :=
    one' (d:=.left) (p:=none) (a:=0) (b:=2)
      (by simp [tF,tE,tD,tC,tB,tA,patch,show (r:Int)+5 ≠ -1 by omega,
                show (r:Int)+5 ≠ 0 by omega,show (r:Int)+5 ≠ 1 by omega,
                show (r:Int)+5 ≠ (r:Int)+2 by omega,show (r:Int)+5 ≠ (r:Int)+3 by omega,
                show (r:Int)+5 ≠ (r:Int)+4 by omega,show ¬ (r:Int)+5 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega)
  have z := s0.comp s1
  have z := z.comp (rscanB r)
  have z := z.comp s2
  have z := z.comp (lscanC r)
  have z := z.comp s3
  have z := z.comp (rscanD r)
  have z := z.comp s4
  have z := z.comp s5
  have z := z.comp s6
  have z := z.comp (lscanF r)
  rw [show 1+1+(r+1)+1+(r+1)+1+(r+2)+1+1+1+(r+4) = 4*r+15 by omega] at z
  exact z

theorem warmExitTape (r : Nat) (x : Int) :
    tG r x =
      (if x = -1 then 6 else if x = 0 then 27 else if x = 1 then 2
       else if 2 ≤ x ∧ x < (r:Int)+4 then 3
       else if x = (r:Int)+4 then 5 else if x = (r:Int)+5 then 2 else 0) := by
  by_cases a : x = (r:Int)+5
  · simp [tG,patch,a,show (r:Int)+5 ≠ -1 by omega,show (r:Int)+5 ≠ 0 by omega,
          show (r:Int)+5 ≠ 1 by omega,show (r:Int)+5 ≠ (r:Int)+4 by omega]
  by_cases b : x = (r:Int)+4
  · simp [tG,tF,patch,b,show (r:Int)+4 ≠ -1 by omega,
          show (r:Int)+4 ≠ 0 by omega,show (r:Int)+4 ≠ 1 by omega]
  by_cases c : x = (r:Int)+3
  · simp [tG,tF,tE,patch,c,show (r:Int)+3 ≠ -1 by omega,
          show (r:Int)+3 ≠ 0 by omega,show (r:Int)+3 ≠ 1 by omega,
          show 2 ≤ (r:Int)+3 by omega]
  by_cases d : x = (r:Int)+2
  · simp [tG,tF,tE,tD,tC,patch,d,show (r:Int)+2 ≠ -1 by omega,
          show (r:Int)+2 ≠ 0 by omega,show (r:Int)+2 ≠ 1 by omega,
          show 2 ≤ (r:Int)+2 by omega]
  by_cases f : x = 0
  · subst x; simp [tG,tF,tE,tD,patch,a,b,c]
  have e : (2 ≤ x ∧ x < (r:Int)+2) ↔ (2 ≤ x ∧ x < (r:Int)+4) := by omega
  simp [tG,tF,tE,tD,tC,tB,tA,patch,a,b,c,d,f,e]

/-- A running seam forces every earlier edge in this precise horizon to be paid. -/
theorem Leg.paid_before {T : Table} {c d : Config} {n : Nat} {w : List Nat}
    (leg : Leg T c n d w) (ready : d.status = .running) {i : Nat} (hi : i < n) :
    Paid T ((system T 22).advance c i) := by
  let S := system T 22
  let k := S.advance c i
  have later (j : Nat) (hj : j ≤ n) : (S.advance c j).status = .running := by
    by_cases stop : (S.advance c j).status = .running
    · exact stop
    exfalso
    have dt : j+(n-j)=n := by omega
    have e := leg.1
    change S.advance c n = d at e
    rw [←dt,S.advance_add,finite_advance_of_stopped T 22 stop] at e
    exact stop (e ▸ ready)
  have runK : k.status = .running := later i (by omega)
  refine ⟨runK,?_⟩
  match e : T k.state (k.tape k.head) with
  | some a => rfl
  | none =>
    have z := later (i+1) (by omega)
    change (step T k).1.status = .running at z
    rw [step_missing T runK e] at z
    cases z

theorem warmPaid (r : Nat) (i : Nat) (hi : i < 4*r+15) :
    Paid raw ((system raw 22).advance (C 25 (-1) (tA r)) i) :=
  (warm r).paid_before rfl hi

#print axioms scan
#print axioms warmExitTape
#print axioms warmPaid
#print axioms warm
end Z2WarmExact
