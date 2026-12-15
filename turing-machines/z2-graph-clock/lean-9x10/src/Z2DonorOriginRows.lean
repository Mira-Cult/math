import Z2DonorCommittedWord

namespace Z2DonorOriginRows
open Z2HeaderWave93Exact Z2DonorCommittedWord Z2DonorFold93 Z2DonorSchedule93Exact

theorem readAt {t : Int→Nat} {h : Int} {w : List Nat} (r : Reads t h w)
    {x : Int} (lo : h≤x) (hi : x<h+(w.length:Int)) : t x∈w := by
  let k := (x-h).toNat
  have e : h+(k:Int)=x := by dsimp [k]; omega
  have p : k<w.length := by omega
  rw [←e,r k p]
  exact List.getElem_mem p

theorem suffixFresh (head : List Nat) (tail : List (List Nat)) :
    suffix 0 (head::tail)=(1::2::head)++suffix 0 tail := by
  rw [suffixSplit]
  rfl

theorem nextHeaderAgrees {t : Int→Nat} {base c d e : Int}
    (ld : base<d) (le : base<e) (dc : d≤c) (ec : e≤c)
    (dFence : d=c ∨ t d=1) (eFence : e=c ∨ t e=1)
    (dBody : ∀ x,base<x→x<d→t x≠1)
    (eBody : ∀ x,base<x→x<e→t x≠1) :
    d=e := by
  by_cases de : d<e
  · rcases dFence with dC|tD
    · omega
    · exact (eBody d ld de tD).elim
  by_cases ed : e<d
  · rcases eFence with eC|tE
    · omega
    · exact (dBody e le ed tE).elim
  omega

theorem readsUnique {t : Int→Nat} {h : Int} {x y : List Nat}
    (rx : Reads t h x) (ry : Reads t h y) (len : x.length=y.length) :
    x=y := by
  apply List.ext_getElem?
  intro i
  by_cases p : i<x.length
  · have q : i<y.length := by omega
    rw [List.getElem?_eq_getElem p,List.getElem?_eq_getElem q,←rx i p,←ry i q]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def chunks : List (List Nat) → List Nat
  | [] => []
  | w::ws => (1::w) ++ chunks ws

theorem chunksFirst (t : Int→Nat) (h : Int) (w : List Nat) (ws : List (List Nat))
    (r : Reads t h (chunks (w::ws))) : t h=1 := by
  have v := r 0 (by simp [chunks])
  change t (h+0)=1 at v
  simpa only [Int.add_zero] using v

theorem freshIsChunks (ws : List (List Nat)) : suffix 0 ws=chunks (ws.map (2::·)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [suffixFresh,ih,chunks]

/-- Two physically read rosters occupying exactly the same interval cannot
    disagree on its header partition when each body excludes header ink 1. -/
theorem partitionUnique (t : Int→Nat) (h : Int) (xs ys : List (List Nat))
    (rx : Reads t h (chunks xs)) (ry : Reads t h (chunks ys))
    (len : (chunks xs).length=(chunks ys).length)
    (px : ∀ w∈xs, ∀ z∈w, z≠1)
    (py : ∀ w∈ys, ∀ z∈w, z≠1) : xs=ys := by
  induction xs generalizing h ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons w ws => simp [chunks] at len
  | cons x xs ih =>
    cases ys with
    | nil => simp [chunks] at len
    | cons y ys =>
      change Reads t h ((1::x)++chunks xs) at rx
      change Reads t h ((1::y)++chunks ys) at ry
      obtain ⟨r0,r1⟩ := readsSplit rx
      obtain ⟨s0,s1⟩ := readsSplit ry
      let c := h+((chunks (x::xs)).length:Int)
      let d := h+(((1::x).length):Int)
      let e := h+(((1::y).length):Int)
      have lX : c=d+((chunks xs).length:Int) := by simp [c,d,chunks]; omega
      have lY : c=e+((chunks ys).length:Int) := by rw [show c=h+((chunks (y::ys)).length:Int) by rw [←len]]; simp [e,chunks]; omega
      have hx : d=c ∨ t d=1 := by
        cases xs with
        | nil => exact Or.inl (by simpa [chunks] using lX.symm)
        | cons w ws => exact Or.inr (chunksFirst t d w ws r1)
      have hy : e=c ∨ t e=1 := by
        cases ys with
        | nil => exact Or.inl (by simpa [chunks] using lY.symm)
        | cons w ws => exact Or.inr (chunksFirst t e w ws s1)
      have block {w : List Nat} (rr : Reads t h (1::w)) (ok : ∀ z∈w,z≠1) :
          ∀ z,h<z→z<h+(((1::w).length):Int)→t z≠1 := by
        intro z lo hi
        let i := (z-h-1).toNat
        have v : h+((i+1:Nat):Int)=z := by dsimp [i]; omega
        have il : i<w.length := by dsimp [i]; simp at hi; omega
        have r := rr (i+1) (by simpa using il)
        change t (h+((i+1:Nat):Int))=w[i] at r
        rw [v] at r
        rw [r]
        exact ok _ (List.getElem_mem il)
      have eq := nextHeaderAgrees (t:=t) (base:=h) (c:=c) (d:=d) (e:=e)
        (by simp [d]; omega) (by simp [e]; omega) (by omega) (by omega) hx hy
        (block r0 (px x (by simp))) (block s0 (py y (by simp)))
      have xylen : (1::x).length=(1::y).length := by
        apply Int.ofNat.inj
        change h+(((1::x).length):Int)=h+(((1::y).length):Int) at eq
        exact Int.add_left_cancel eq
      have same := (List.cons.inj (readsUnique r0 s0 xylen)).2
      change Reads t d (chunks xs) at r1
      change Reads t e (chunks ys) at s1
      rw [←eq] at s1
      have tailLen : (chunks xs).length=(chunks ys).length := by omega
      have tails := ih d ys r1 s1 tailLen
        (fun w hw => px w (List.mem_cons_of_mem x hw))
        (fun w hw => py w (List.mem_cons_of_mem y hw))
      rw [same,tails]

def columns (a : Nat→List Nat) (j : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => a j :: columns a (j+1) n

theorem columnsLen (w : Nat→List Nat) (j n : Nat) : (columns w j n).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [columns,ih]

theorem columnsRead (t : Int→Nat) (a : Nat→Int) (w : Nat→List Nat) (j n : Nat)
    (shape : ∀ k, j≤k→k<j+n→a (k+1)=a k+(((1::w k).length):Int))
    (read : ∀ k, j≤k→k<j+n→Reads t (a k) (1::w k)) :
    Reads t (a j) (chunks (columns w j n)) ∧
      a (j+n)=a j+((chunks (columns w j n)).length:Int) := by
  induction n generalizing j with
  | zero => simp [columns,chunks,Reads]
  | succ n ih =>
    have ⟨rr,ee⟩ := ih (j+1) (by intro k l h; exact shape k (by omega) (by omega))
      (by intro k l h; exact read k (by omega) (by omega))
    have nn := shape j (by omega) (by omega)
    constructor
    · change Reads t (a j) ((1::w j)++chunks (columns w (j+1) n))
      exact Z2DonorPivotWord.readsAppend (read j (by omega) (by omega)) (by rwa [←nn])
    · rw [show j+(n+1)=j+1+n by omega,ee,nn]
      simp only [columns,chunks,List.length_append,Int.natCast_add]
      omega

theorem originRoster {t z : Int→Nat} {h E U : Int} {a : Nat→Int} {B j n : Nat}
    {ws : List (List Nat)} {w : Nat→List Nat}
    (out : ExactWord t z h (a j) (a (j+n)) E U B ws)
    (ok : ∀ x∈ws, PlainBody x)
    (shape : ∀ k, j≤k→k<j+n→a (k+1)=a k+(((1::w k).length):Int))
    (read : ∀ k, j≤k→k<j+n→Reads t (a k) (1::w k))
    (body : ∀ x∈columns w j n, ∀ y∈x, y≠1) :
    ws.map (2::·)=columns w j n := by
  have c := columnsRead t a w j n shape read
  have r := out.input
  rw [freshIsChunks] at r
  apply partitionUnique t (a j) _ _ r c.1 _ _ body
  · have e := out.inputEnd
    rw [freshIsChunks] at e
    apply Int.ofNat.inj
    exact Int.add_left_cancel (e.symm.trans c.2)
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hy with e|e
    · omega
    · rcases ok v hv y e with e|e <;> omega

theorem columnsAt (w : Nat→List Nat) (j n i : Nat) (hi : i<n) :
    (columns w j n)[i]'(by rwa [columnsLen])=w (j+i) := by
  induction n generalizing j i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [columns]
    | succ i =>
      have ti : i<n := by omega
      have eq : j+1+i=j+(i+1) := by omega
      simpa only [columns,List.getElem_cons_succ,eq] using ih (j+1) i ti

theorem originAt {w : Nat→List Nat} {ws : List (List Nat)} {j n : Nat}
    (eq : ws.map (2::·)=columns w j n) :
    ws.length=n ∧ ∀ i (il : i<ws.length), w (j+i)=2::ws[i] := by
  have len := congrArg List.length eq
  rw [List.length_map,columnsLen] at len
  refine ⟨len,?_⟩
  intro i il
  have e := congrArg (fun l : List (List Nat) => l[i]?) eq
  have rl : i<(columns w j n).length := by rw [columnsLen,←len]; exact il
  have ll : i<(ws.map (2::·)).length := by simpa using il
  rw [List.getElem?_eq_getElem ll,List.getElem?_eq_getElem rl,List.getElem_map,
    columnsAt w j n i (by omega)] at e
  exact (Option.some.inj e).symm

end Z2DonorOriginRows
#print axioms Z2DonorOriginRows.originAt
#print axioms Z2DonorOriginRows.originRoster
#print axioms Z2DonorOriginRows.partitionUnique
