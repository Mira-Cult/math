import Z2Prelude93RefundExact
import Z2Prelude93CanonicalCut

namespace Z2RefundProducer
open TMLib.Sparse Z2WarmExact Z2RefundExact Z2CanonicalCut

structure Shape (t : Int → Nat) (p u c E : Int) : Prop where
  ordered : p<u ∧ u≤c ∧ c+1<E
  pivot : t p=27
  firstDelimiter : t u=1
  cutoff : t c=1
  firstStock : t (c+1)=5
  pivotBody : ∀ z, p<z → z<u → t z=2 ∨ t z=3
  interior : ∀ z, p<z → z≤c → t z=1 ∨ t z=2 ∨ t z=3
  stock : ∀ z, c<z → z<E → t z=3 ∨ t z=5

def red (t : Int → Nat) (x : Int) : Nat := if t x=3 then 2 else 0
def supply (t : Int → Nat) (p u : Int) : Nat := (offsets (red t) p u).length
def addr (t : Int → Nat) (p u : Int) (j : Nat) : Int := stockAt (red t) p u j
def owner (t : Int → Nat) (p u : Int) (k : Nat) : Int :=
  if k=0 then p else addr t p u (k-1)

variable {t : Int → Nat} {p u c E : Int}
variable (g : Shape t p u c E)
include g

omit g in
theorem addr_bounds {j : Nat} (jpos : j<supply t p u) :
    p<addr t p u j ∧ addr t p u j<u ∧ t (addr t p u j)=3 := by
  obtain ⟨l,r,k⟩ := offsetInfo (t:=red t) (a:=p) (b:=u) jpos
  change red t (addr t p u j)=2 at k
  refine ⟨l,r,?_⟩
  by_cases e : t (addr t p u j)=3
  · exact e
  · simp [red,e] at k

theorem addr_eof : addr t p u (supply t p u)=u :=
  atEOF g.ordered.1

theorem addr_order {i j : Nat} (ij : i<j) (jmax : j≤supply t p u) :
    addr t p u i < addr t p u j :=
  stockOrder g.ordered.1 ij jmax

omit g in
theorem addr_complete {x : Int} (hp : p<x) (hu : x<u) (r : t x=3) :
    ∃ j<supply t p u, addr t p u j=x :=
  enumerate (t:=red t) hp hu (by simp [red,r])

theorem owner_info {k : Nat} (kb : k≤supply t p u) :
    p≤owner t p u k ∧ owner t p u k<u ∧
    (owner t p u k=p ∨ t (owner t p u k)=3) := by
  by_cases e : k=0
  · subst k; simp [owner,g.ordered.1]
  · obtain ⟨l,r,a⟩ := addr_bounds (t:=t) (p:=p) (u:=u) (j:=k-1) (by omega)
    simp [owner,e]; exact ⟨by omega,r,Or.inr a⟩

theorem next_after_owner {k : Nat} (kb : k≤supply t p u) :
    owner t p u k < addr t p u k := by
  by_cases e : k=0
  · by_cases z : k=supply t p u
    · have vv : addr t p u k = u := by rw [z,addr_eof g]
      rw [show owner t p u k=p by simp [owner,e],vv]
      exact g.ordered.1
    · simpa [owner,e] using (addr_bounds (t:=t) (p:=p) (u:=u) (j:=k) (by omega)).1
  · simp only [owner,e,if_false]
    exact addr_order g (by omega) kb

theorem no_between {k : Nat} (kb : k≤supply t p u) {z : Int}
    (ol : owner t p u k < z) (zr : z < addr t p u k) : t z=2 := by
  have oo := owner_info g kb
  have ph : p<z := by omega
  have zh : z<u := by
    by_cases e : k=supply t p u
    · rw [e,addr_eof g] at zr
      exact zr
    · have e' := (addr_bounds (t:=t) (p:=p) (u:=u) (j:=k) (by omega)).2.1
      omega
  rcases g.pivotBody z ph zh with x | r
  · exact x
  obtain ⟨j,jb,e⟩ := addr_complete (t:=t) (p:=p) (u:=u) ph zh r
  have jk : j<k := by
    by_cases jlo : j<k
    · exact jlo
    by_cases je : j=k
    · rw [je] at e; omega
    · have := addr_order g (i:=k) (j:=j) (by omega) (by omega)
      omega
  have pre : addr t p u j ≤ owner t p u k := by
    have nz : k≠0 := by omega
    simp only [owner,nz,if_false]
    by_cases le : j=k-1
    · simp [le]
    · have := addr_order g (i:=j) (j:=k-1) (by omega) (by omega)
      omega
  omega

def frame (t : Int → Nat) (p E y o z : Int) : Nat :=
  if p<z ∧ z≤o ∧ t z=3 then 31
  else if y<z ∧ z<E ∧ t z=5 then 2 else t z

omit g in
theorem frameSame {y o z : Int} (hp : ¬ (p<z ∧ z≤o))
    (hs : ¬ (y<z ∧ z<E)) :
    frame t p E y o z = t z := by
  simp [frame,show ¬(p<z ∧ z≤o ∧ t z=3) from fun b => hp ⟨b.1,b.2.1⟩,
    show ¬(y<z ∧ z<E ∧ t z=5) from fun b => hs ⟨b.1,b.2.1⟩]

theorem admission {y : Int} (yf : c+1<y) (ye : y<E) (ink : t y=3)
    {k : Nat} (kb : k≤supply t p u) :
    ReplyAdmits (frame t p E y (owner t p u k)) (owner t p u k)
      (addr t p u k) (c+1) y := by
  let o := owner t p u k
  let v := addr t p u k
  have ol := owner_info g kb
  have ov := next_after_owner g kb
  have vu : v≤u := by
    by_cases e : k=supply t p u
    · have z : v=u := by dsimp [v]; rw [e,addr_eof g]
      omega
    · have z := (addr_bounds (t:=t) (p:=p) (u:=u) (j:=k) (by omega)).2.1
      omega
  have uc := g.ordered.2.1
  have same (z : Int) (oz : o<z) (zy : z≤y) :
      frame t p E y o z=t z :=
    frameSame (by omega) (by omega)
  refine
    { order := ⟨ov,by dsimp [v] at *; omega,yf⟩
      debtor := (same _ (by dsimp [o,v] at *; omega) (by omega)).trans ink
      owner := ?_
      target := ?_
      stock := (same _ (by dsimp [o,v] at *; omega) (by omega)).trans g.firstStock
      findOwner := ?_
      findTarget := ?_
      headToStock := ?_
      findDebt := ?_ }
  · by_cases e : k=0
    · have f : o=p := by simp [o,owner,e]
      change frame t p E y o o=27 ∨ frame t p E y o o=31
      left
      rw [f]
      exact (frameSame (by omega) (by dsimp [o,v] at *; omega)).trans g.pivot
    · have zz := addr_bounds (t:=t) (p:=p) (u:=u) (j:=k-1) (by omega)
      have ow : p<o ∧ t o=3 := by simpa [o,owner,e] using And.intro zz.1 zz.2.2
      right
      change frame t p E y o o=31
      simp [frame,ow.1,ow.2]
  · rw [same _ ov (by dsimp [v] at *; omega)]
    by_cases e : k=supply t p u
    · have z : v=u := by dsimp [v]; rw [e,addr_eof g]
      left
      change t v=1
      rw [z]
      exact g.firstDelimiter
    · exact Or.inr (addr_bounds (t:=t) (p:=p) (u:=u) (j:=k) (by omega)).2.2
  · intro z oz zy
    rw [same z oz (by omega)]
    by_cases zc : z≤c
    · rcases g.interior z (by dsimp [o] at *; omega) zc with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · rcases g.stock z (by omega) (by omega) with a | a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr a))
  · intro z oz zv
    rw [same z oz (by dsimp [v] at *; omega)]
    exact no_between g kb oz zv
  · intro z vz zf
    rw [same z (by dsimp [o,v] at *; omega) (by omega)]
    exact g.interior z (by dsimp [o,v] at *; omega) (by omega)
  · intro z fz zy
    rw [same z (by dsimp [o,v] at *; omega) (by omega)]
    exact g.stock z (by omega) (by omega)

omit g in
theorem shiftR {y o : Int} (ink : t y=3) :
    frame t p E (y-1) o = frame t p E y o := by
  funext z
  have eq : ((y-1<z ∧ z<E ∧ t z=5) ↔ (y<z ∧ z<E ∧ t z=5)) := by
    constructor
    · intro h
      have ne : z≠y := by intro e; subst z; omega
      exact ⟨by omega,h.2⟩
    · intro h
      exact ⟨by omega,h.2⟩
  simp [frame,eq]

omit g in
theorem shiftX {y o : Int} (oy : o<y) (ye : y<E) (ink : t y=5) :
    patch (frame t p E y o) y 2 = frame t p E (y-1) o := by
  funext z
  by_cases e : z=y
  · simp [patch,frame,e,show ¬ y≤o by omega,ye,ink,show y-1<y by omega]
  · have eq : (y-1<z ∧ z<E ∧ t z=5) ↔ (y<z ∧ z<E ∧ t z=5) := by omega
    simp [patch,e,frame,eq]

theorem responseFrame {y : Int} (yf : c+1<y) (ye : y<E) (ink : t y=3)
    {k : Nat} (kb : k≤supply t p u) :
    response (frame t p E y (owner t p u k)) (addr t p u k) =
      frame t p E (y-1) (owner t p u (if k<supply t p u then k+1 else k)) := by
  let o := owner t p u k
  let v := addr t p u k
  have adm := admission g yf ye ink kb
  have after := next_after_owner g kb
  have ob := owner_info g kb
  by_cases live : k<supply t p u
  · have vv := addr_bounds (t:=t) (p:=p) (u:=u) live
    have next : owner t p u (k+1) = v := by simp [owner,v]
    have read : frame t p E y o v=3 := by
      exact (frameSame (by dsimp [v,o] at *; omega)
        (by have := g.ordered; dsimp [v,o] at *; omega)).trans vv.2.2
    rw [if_pos live,next,shiftR ink,soundSuppression _ _ read]
    funext z
    by_cases eq : z=v
    · have l : p<v := vv.1
      have r : t v=3 := vv.2.2
      simp [patch,frame,eq,l,r]
    · have cond : (p<z ∧ z≤v ∧ t z=3) ↔ (p<z ∧ z≤o ∧ t z=3) := by
        constructor
        · intro hh
          by_cases h : z≤o
          · exact ⟨hh.1,h,hh.2.2⟩
          · have nz := no_between g kb (z:=z) (by dsimp [v,o] at *; omega)
              (by dsimp [v,o] at *; omega)
            omega
        · intro hh
          exact ⟨hh.1,by dsimp [v,o] at *; omega,hh.2.2⟩
      simp [patch,frame,eq,cond]
  · have lim : k=supply t p u := by omega
    have ve : v=u := by dsimp [v]; rw [lim,addr_eof g]
    have read : frame t p E y o v=1 := by
      rw [ve]
      exact (frameSame (by dsimp [v,o] at *; omega)
        (by have := g.ordered; omega)).trans g.firstDelimiter
    rw [if_neg live,shiftR ink,noSuppression _ _ read]

def requested (t : Int → Nat) (start : Int) : Nat → Nat
  | 0 => 0
  | i+1 => requested t start i + if t (start-i)=3 then 1 else 0

def used (t : Int → Nat) (p u start : Int) (i : Nat) : Nat :=
  min (supply t p u) (requested t start i)

omit g in
theorem usedR {start : Int} {i : Nat} (ink : t (start-i)=3) :
    used t p u start (i+1) =
      if used t p u start i < supply t p u then used t p u start i+1
      else used t p u start i := by
  simp only [used,requested,ink,if_pos]
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

omit g in
theorem usedX {start : Int} {i : Nat} (ink : t (start-i)=5) :
    used t p u start (i+1) = used t p u start i := by
  simp [used,requested,ink]

def command (t : Int → Nat) (p u c start : Int) (i : Nat) : Cell :=
  if t (start-i)=3 then
    .R (owner t p u (used t p u start i)) (addr t p u (used t p u start i)) (c+1)
  else .X

theorem runtime (n : Nat) (bound : c ≤ E-1-(n:Int)) :
    let start := E-1
    let cmd := command t p u c start
    (∀ i<n, (cmd i).ok (playTape cmd t start i) (start-i)) ∧
    playTape cmd t start n = frame t p E (start-n) (owner t p u (used t p u start n)) := by
  dsimp only
  let start := E-1
  let cmd := command t p u c start
  change (∀ i<n, (cmd i).ok (playTape cmd t start i) (start-i)) ∧
    playTape cmd t start n = frame t p E (start-n) (owner t p u (used t p u start n))
  induction n with
  | zero =>
    refine ⟨fun i hi => (Nat.not_lt_zero _ hi).elim,?_⟩
    funext z
    have az : ¬ (p<z ∧ z≤p) := by omega
    have hz : ¬ (start<z ∧ z<E) := by dsimp [start]; omega
    simpa [playTape,used,requested,owner] using
      (frameSame (t:=t) (y:=start) (o:=p) (z:=z) az hz).symm
  | succ n ih =>
    obtain ⟨prior,eq⟩ := ih (by omega)
    let y := start-(n:Int)
    let k := used t p u start n
    let o := owner t p u k
    have kb : k≤supply t p u := Nat.min_le_left _ _
    have yl : c<y := by dsimp [y,start]; omega
    have yr : y<E := by dsimp [y,start]; omega
    have ob := owner_info g kb
    have ofc : o<y := by have := g.ordered; dsimp [o] at *; omega
    have here : (cmd n).ok (playTape cmd t start n) y ∧
        (cmd n).rewrite (playTape cmd t start n) y =
          frame t p E (y-1) (owner t p u (used t p u start (n+1))) := by
      rw [eq]
      change (cmd n).ok (frame t p E y o) y ∧ _
      rcases g.stock y yl yr with ink | ink
      · have yf : c+1<y := by
          have nE : y ≠ c+1 := by
            intro e
            have h := g.firstStock
            rw [← e,ink] at h
            omega
          omega
        have cmdR : cmd n = Cell.R o (addr t p u k) (c+1) := by
          change command t p u c start n = _
          simp [command,show t (start-(n:Int))=3 from ink,o,k]
        rw [cmdR]
        constructor
        · exact admission g yf yr ink kb
        · change response (frame t p E y o) (addr t p u k) = _
          rw [usedR (t:=t) (p:=p) (u:=u) (start:=start) (i:=n) ink]
          exact responseFrame g yf yr ink kb
      · have cmdX : cmd n = Cell.X := by
          change command t p u c start n = _
          simp [command,show t (start-(n:Int))=5 from ink]
        rw [cmdX]
        constructor
        · change frame t p E y o y=5
          exact (frameSame (by omega) (by omega)).trans ink
        · change patch (frame t p E y o) y 2 = _
          rw [usedX (t:=t) (p:=p) (u:=u) (start:=start) (i:=n) ink]
          exact shiftX ofc yr ink
    constructor
    · intro i hi
      by_cases e : i=n
      · subst i; exact here.1
      · exact prior i (by omega)
    · change (cmd n).rewrite (playTape cmd t start n) y = _
      rw [show start-((n+1:Nat):Int)=y-1 by dsimp [y]; omega]
      exact here.2

def finalTape (t : Int → Nat) (p u c E : Int) : Int → Nat :=
  let n := (E-1-c).toNat
  let spent := used t p u (E-1) n
  patch (patch (frame t p E c (owner t p u spent)) c 5) p 6

/-- Uniform ordered mixed refund. No command roster or runtime admission is
    supplied. The immutable finite R table chooses the first unsuppressed
    address or the actual next delimiter once supply is exhausted. -/
theorem fromShape :
    let n := (E-1-c).toNat
    let cmd := command t p u c (E-1)
    Leg raw (C 6 (E-1) t) (playCost cmd (E-1) n + (1+(c-p).toNat))
      (C 23 (p+1) (finalTape t p u c E)) [] := by
  let n := (E-1-c).toNat
  let cmd := command t p u c (E-1)
  let k := used t p u (E-1) n
  let o := owner t p u k
  have ord := g.ordered
  have length : E-1-(n:Int)=c := by dsimp [n]; omega
  obtain ⟨ok,eq⟩ := runtime g n (by omega)
  rw [length] at eq
  have kb : k≤supply t p u := Nat.min_le_left _ _
  have oo := owner_info g kb
  have vv (z : Int) (pz : p<z) (zc : z<c) :
      frame t p E c o z=1 ∨ frame t p E c o z=2 ∨
        frame t p E c o z=3 ∨ frame t p E c o z=31 := by
    by_cases e : p<z ∧ z≤o ∧ t z=3
    · exact Or.inr (Or.inr (Or.inr (by simp [frame,e])))
    · have r : ¬ (c<z ∧ z<E ∧ t z=5) := by omega
      simpa only [frame,e,r,if_false] using
        (g.interior z pz (by omega)).elim Or.inl
          (fun q => Or.inr (q.elim Or.inl (fun r => Or.inr (Or.inl r))))
  have lc : playTape cmd t (E-1) n c=1 := by
    rw [eq]
    exact (frameSame (by dsimp [o,k] at *; omega) (by omega)).trans g.cutoff
  have pv : playTape cmd t (E-1) n p=27 := by
    rw [eq]
    exact (frameSame (by omega) (by omega)).trans g.pivot
  have z := refund cmd t E c p n length ok (by omega) lc pv (by
    intro z zp zc
    rw [eq]
    exact vv z zp zc)
  rw [eq] at z
  exact z

/-- The number of requests served never exceeds the physical supply. A
    short supply drives every subsequent R to the delimiter instead. -/
theorem exhausted {n : Nat} (h : supply t p u ≤ requested t (E-1) n) :
    addr t p u (used t p u (E-1) n)=u := by
  rw [show used t p u (E-1) n=supply t p u from Nat.min_eq_left h]
  exact addr_eof g

#print axioms fromShape
#print axioms runtime
#print axioms responseFrame
#print axioms admission
#print axioms no_between
end Z2RefundProducer
