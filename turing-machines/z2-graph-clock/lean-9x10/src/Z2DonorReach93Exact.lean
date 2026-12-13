import Z2DonorSchedule93Exact

namespace Z2DonorReach93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2DonorCredit93Exact
open Z2DonorLedger93Exact Z2HeaderWave93Exact Z2HeaderCaller93Exact Z2StrictHeader93Exact
open Z2DonorSchedule93Exact

structure Lane (t : Tape) (c E : Int) : Prop where
  order : c<E
  cutoff : t c=5
  right : Corridor [1,2,3] t c E
  blank : ∀ x,E≤x → t x=0

theorem Lane.next {t t' : Tape} {c E E' : Int} (v : Lane t c E)
    (bound : E≤E') (old : ∀x,c≤x→x<E→t' x=t x)
    (fresh : ∀x,E≤x→x<E'→t' x∈[1,2,3])
    (blank : ∀x,E'≤x→t' x=0) : Lane t' c E' := by
  refine ⟨by have := v.order; omega, (old c (by omega) v.order).trans v.cutoff,?_,blank⟩
  intro x lo hi
  by_cases prev:x<E
  · rw [old x (by omega) prev]
    exact v.right x lo prev
  · exact fresh x (by omega) hi

theorem Lane.append {t : Tape} {c E : Int} (v : Lane t c E)
    {x : Nat} (member : x∈[1,2,3]) : Lane (patch t E x) c (E+1) := by
  apply v.next (by omega)
  · intro h _ hi; simp [patch,show h≠E by omega]
  · intro h lo hi
    have he : h=E := by omega
    rw [he,patch,if_pos rfl]
    exact member
  · intro h hi; simp [patch,show h≠E by omega,v.blank h (by omega)]

theorem readIndex {w : List Nat} {t : Tape} {a x : Int} (rw : Reads t a w)
    (sx : a≤x ∧ x<a+(w.length:Int)) : t x∈w := by
  let i := (x-a).toNat
  have pos : i<w.length := by dsimp [i]; omega
  have eq : a+(i:Int)=x := by dsimp [i]; omega
  have rr := rw i pos
  rw [eq] at rr
  rw [rr]
  exact List.getElem_mem pos

theorem headRead {t : Tape} {h : Int} {g : Nat} {w : List Nat} (r : Reads t h (g::w)) :
    t h=g := by
  have q := r 0 (by simp)
  change t (h+0)=g at q
  simpa using q

theorem tailRead {t : Tape} {h : Int} {g : Nat} {w : List Nat} (r : Reads t h (g::w)) :
    Reads t (h+1) w := by
  intro i hi
  have q := r (i+1) (by simp; omega)
  simp only [List.getElem_cons_succ] at q
  simpa only [show h+((i+1:Nat):Int)=h+1+(i:Int) by omega] using q

theorem transferRead {t t' : Tape} {h : Int} {w : List Nat} (r : Reads t h w)
    (g : ∀x,h≤x→x<h+(w.length:Int)→t' x=t x) : Reads t' h w := by
  intro i hi
  rw [g _ (by omega) (by omega),r i hi]

theorem bodyAlphabet {w : List Nat} (b : Body w) :
    ∀ g∈w, g∈[1,2,3,14] := by
  cases b with
  | new k =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|p
    · simp
    · rcases alphabet k g p with e|e|e <;> simp [e]
  | earlier k =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|p
    · simp
    · rcases alphabet k g p with e|e|e <;> simp [e]

theorem rosterAlphabet {w : List Nat} (b : Roster w) :
    ∀ g∈w, g∈[1,2,3,14] := by
  induction b with
  | last b => exact bodyAlphabet b
  | more b _ ih =>
    intro g hg
    rcases List.mem_append.mp hg with p|p
    · exact bodyAlphabet b g p
    · rcases List.mem_cons.mp p with rfl|q
      · simp
      · exact ih g q

inductive Remaining : List Nat → Prop
  | nil : Remaining []
  | x {w} (r : Remaining w) : Remaining (2::w)
  | rod {w} (r : Remaining w) : Remaining (3::w)
  | ins {w} (r : Remaining w) : Remaining (14::w)
  | header {w} (r : Roster w) : Remaining (1::w)

theorem Remaining.alphabet {w : List Nat} (a : Remaining w) :
    ∀ g∈w, g∈[1,2,3,14] := by
  induction a with
  | nil => simp
  | x _ ih => intro g h; rcases List.mem_cons.mp h with rfl|h; simp; exact ih g h
  | rod _ ih => intro g h; rcases List.mem_cons.mp h with rfl|h; simp; exact ih g h
  | ins _ ih => intro g h; rcases List.mem_cons.mp h with rfl|h; simp; exact ih g h
  | header r =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|x
    · simp
    · exact rosterAlphabet r g x

theorem Stamped.roster {w : List Nat} (s : Stamped w) : Roster w := by
  induction s with
  | last b => exact .last (.earlier b)
  | more b _ ih => exact .more (.earlier b) ih

theorem tailBefore {w v : List Nat} {a : Bool} (body : TailOK a w)
    (r : Remaining v) : Remaining (w++v) := by
  induction body with
  | nil _ => exact r
  | rod _ ih => exact .rod ih
  | slot _ ih => exact .x ih
  | credit _ ih => exact .ins ih

theorem stampedRemainder {w : List Nat} (s : Stamped w) :
    ∃ rest, w=3::rest ∧ Remaining rest := by
  cases s with
  | last a =>
    exact ⟨_,rfl,by simpa using tailBefore a Remaining.nil⟩
  | more a p =>
    exact ⟨_,rfl,tailBefore a (.header (Stamped.roster p))⟩

theorem narrow {w : List Nat} {t : Tape} {h c E : Int}
    (v : Lane t c E) (past : c=h+(w.length:Int)) (r : Reads t h w) (m : Remaining w) :
    Admitted t h E := by
  intro x lo hi
  by_cases leftSide:x<c
  · have b := m.alphabet (t x) (readIndex r ⟨by omega,by omega⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b ⊢
    rcases b with h|h|h|h <;> simp [h]
  by_cases equal:x=c
  · rw [equal,v.cutoff]; simp
  · have b := v.right x (by omega) hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b ⊢
    rcases b with h|h|h <;> simp [h]

theorem oldEnd {c E h : Int} (ge : h≤c) (ok : c<E) :
    ∃ n : Nat,E=h+(n:Int)+1 :=
  ⟨(E-h-1).toNat,by omega⟩

/-- An authenticated strict suffix yields the finite paid donor schedule.
    The induction decreases the number of original source cells remaining;
    appended clone letters never enter this source roster. -/
theorem strictReach (k : Nat) :
    ∀ (w : List Nat) (t : Tape) (h c E : Int),
      w.length=k → c=h+(w.length:Int) → Reads t h w → Remaining w → Lane t c E →
      ∃ E' v, Schedule c h E t E' v ∧ Lane v c E' := by
  refine Nat.strongRecOn k ?_
  intro k ih w t h c E len endAt reading remaining lane
  next =>
    have order := lane.order
    cases remaining with
    | nil =>
      have eq : c=h := by simpa using endAt
      rw [eq] at lane ⊢
      exact ⟨E,t,.ready E t,lane⟩
    | @x xs r =>
      have past : h<c := by simp at endAt; omega
      obtain ⟨n,en⟩ := oldEnd (by omega : h≤c) order
      have old : Reads t (h+1) xs := tailRead reading
      have t' : Reads (patch t E 2) (h+1) xs :=
        transferRead old (by intro x lo hi; simp [patch,show x≠E by simp at endAt; omega])
      have wh : xs.length<k := by simp at len; omega
      have end' : c=h+1+(xs.length:Int) := by simp at endAt; omega
      obtain ⟨E',v,tl,valid⟩ := ih xs.length wh xs (patch t E 2) (h+1) c (E+1)
        rfl end' t' r (lane.append (by simp))
      have safe : Corridor [1,2,3,5,14,31] t h E := by
        intro x lo hi
        have q := narrow lane endAt reading (.x r) x lo hi
        exact List.mem_append_left [31] q
      rw [en] at tl safe
      have blk := lane.blank E (by omega)
      rw [en] at blk ⊢
      have eq : h+(n:Int)+1+1=h+(n:Int)+2 := by omega
      rw [eq] at tl
      exact ⟨E',v,.copyX past (headRead reading) blk safe tl,valid⟩
    | @rod xs r =>
      have past : h<c := by simp at endAt; omega
      obtain ⟨n,en⟩ := oldEnd (by omega : h≤c) order
      have old : Reads t (h+1) xs := tailRead reading
      have t' : Reads (patch t E 3) (h+1) xs :=
        transferRead old (by intro x lo hi; simp [patch,show x≠E by simp at endAt; omega])
      have wh : xs.length<k := by simp at len; omega
      have end' : c=h+1+(xs.length:Int) := by simp at endAt; omega
      obtain ⟨E',v,tl,valid⟩ := ih xs.length wh xs (patch t E 3) (h+1) c (E+1)
        rfl end' t' r (lane.append (by simp))
      have safe := narrow lane endAt reading (.rod r)
      rw [en] at tl safe
      have blk := lane.blank E (by omega)
      rw [en] at blk ⊢
      have eq : h+(n:Int)+1+1=h+(n:Int)+2 := by omega
      rw [eq] at tl
      exact ⟨E',v,.copyR past (headRead reading) blk safe tl,valid⟩
    | @ins xs r =>
      have past : h<c := by simp at endAt; omega
      obtain ⟨n,en⟩ := oldEnd (by omega : h≤c) order
      let U := h+(n:Int)+3+((headings t h n).length:Int)
      let u := creditedOutput t h n
      have out1 (x : Int) (lo : h<x) (hi : x<E) : u x=t x := by
        simp [u,creditedOutput,show x≠h by omega,show ¬ h+(n:Int)+1≤x by omega]
      have out2 (x : Int) (lo : E≤x) (hi : x<U) : u x=2 := by
        change (if x=h then 2 else if h+(n:Int)+1≤x ∧ x<U then 2 else t x)=2
        rw [if_neg (show x≠h by omega),if_pos (show h+(n:Int)+1≤x ∧ x<U by omega)]
      have uLane : Lane u c U := lane.next (by dsimp [U]; omega)
        (fun x lo hi => out1 x (by omega) hi) (fun x lo hi => by rw [out2 x lo hi]; simp)
        (by
          intro x xx
          have old : t x=0 := lane.blank x (by dsimp [U] at xx; omega)
          change (if x=h then 2 else if h+(n:Int)+1≤x ∧ x<U then 2 else t x)=0
          rw [if_neg (show x≠h by dsimp [U] at xx; omega),
              if_neg (show ¬ (h+(n:Int)+1≤x ∧ x<U) by omega),old])
      have rt : Reads u (h+1) xs := transferRead (tailRead reading) (fun x a b =>
        out1 x (by omega) (by simp at endAt; omega))
      have wh : xs.length<k := by simp at len; omega
      have end' : c=h+1+(xs.length:Int) := by simp at endAt; omega
      obtain ⟨E',v,tl,vl⟩ := ih xs.length wh xs u (h+1) c U rfl end' rt r uLane
      have safe := narrow lane endAt reading (.ins r)
      have blank := lane.blank
      rw [en] at safe blank ⊢
      exact ⟨E',v,.credit past (headRead reading) blank safe tl,vl⟩
    | @header xs r =>
      have atC : c=h+1+(xs.length:Int) := by simp at endAt; omega
      obtain ⟨n,en⟩ := oldEnd (Int.le_refl c) order
      have tailRd := tailRead reading
      have cb := lane.cutoff
      have cc := lane.right
      have clean := lane.blank
      rw [atC] at cb
      rw [en,atC] at cc clean
      obtain ⟨out,⟨f,op⟩,typed,lng,_⟩ := headerWave t h xs n r tailRd (headRead reading) cb cc clean
      obtain ⟨rest,eq,rem⟩ := stampedRemainder typed
      let prep := overlay (patch t h 7) (h+1) out
      let v := closeTape prep h E
      have between : h+1<c := by rw [eq] at lng; simp at lng; omega
      have readRest : Reads v (h+2) rest := by
        intro i hi
        let x : Int := h+2+(i:Int)
        have lix : h+1<x := by dsimp [x]; omega
        have hix : x<c := by dsimp [x]; rw [eq] at lng; simp at lng; omega
        have mid : x=h+1+((i+1:Nat):Int) := by dsimp [x]; omega
        have z := overlayAt (patch t h 7) (h+1) out
          (i:=i+1) (by rw [eq]; simp; omega)
        rw [←mid] at z
        have widx : out[i+1]'(by rw [eq]; simp; omega)=rest[i] := by
          subst out
          rfl
        change v x=rest[i]
        rw [show v x=prep x by simp [v,closeTape,patch,show x≠E by omega,
           show x≠E+1 by omega,show x≠h by omega,show x≠h+1 by omega]]
        exact z.trans widx
      have old (x : Int) (lo : c≤x) (hi : x<E) : v x=t x := by
        have lim : h+1+(out.length:Int)≤x := by rw [lng,←atC]; exact lo
        have p : prep x=t x := by
          change overlay (patch t h 7) (h+1) out x=t x
          rw [overlayOutside _ _ _ _ (.inr lim)]
          simp [patch,show x≠h by omega]
        simp [v,closeTape,patch,show x≠h by omega,show x≠h+1 by omega,show x≠E by omega,
          show x≠E+1 by omega,p]
      have outLane : Lane v c (E+2) := lane.next (by omega) old
        (by
          intro x lo hi
          have enew : x=E ∨ x=E+1 := by omega
          rcases enew with ex|ex <;> rw [ex]
          · simp [v,closeTape,patch,show E≠h by omega, show E≠h+1 by omega,show E≠E+1 by omega]
          · simp [v,closeTape,patch,show E+1≠h by omega,show E+1≠h+1 by omega])
        (by
          intro x hi
          have p : prep x=t x := by
            change overlay (patch t h 7) (h+1) out x=t x
            rw [overlayOutside _ _ _ _ (.inr (by rw [lng,←atC]; omega))]
            simp [patch,show x≠h by omega]
          simp [v,closeTape,patch,show x≠h by omega,show x≠h+1 by omega,show x≠E by omega,
            show x≠E+1 by omega,p,lane.blank x (by omega)])
      have wh : rest.length<k := by rw [eq] at lng; simp at lng len; omega
      have stop : c=h+2+(rest.length:Int) := by rw [eq] at lng; simp at lng; omega
      obtain ⟨A,b,walk,valid⟩ := ih rest.length wh rest v (h+2) c (E+2)
        rfl stop readRest rem outLane
      have edge : E+2=c+(n:Int)+3 := by omega
      rw [edge] at walk
      simp only [v,en] at walk
      rw [en] at ⊢
      have right : Corridor [1,2,3] t c (c+(n:Int)+1) := en ▸ lane.right
      have blanks : ∀ x,c+(n:Int)+1≤x → t x=0 := en ▸ lane.blank
      exact ⟨A,b,.header atC (headRead reading) lane.cutoff r tailRd op right blanks walk,valid⟩

theorem Entry.lane {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    Lane t c E := ⟨g.order.2.2,g.cutoff,g.right,g.blank⟩

theorem Entry.step {t t' : Tape} {h u c E E' : Int} (g : Entry t h u c E)
    (active : h<u) (old : ∀x,h+1≤x→x<c→t' x=t x)
    (lane : Lane t' c E') : Entry t' (h+1) u c E' := by
  have hu := g.order.2.1
  refine ⟨⟨by omega,hu,lane.order⟩,?_,?_,?_,lane.cutoff,lane.right,lane.blank⟩
  · intro x hx ur
    rw [old x hx (by omega)]
    exact g.pivot x (by omega) ur
  · intro x y lo hi uy X
    rw [old x lo (by omega)] at X
    rw [old y (by omega) (by omega)]
    exact g.noLateSuppression x y (by omega) hi uy X
  · rcases g.strict with eq|⟨w,r,rd,eq⟩
    · exact Or.inl eq
    · refine Or.inr ⟨w,r,transferRead rd ?_,eq⟩
      intro x lo hi
      exact old x (by omega) (by omega)

theorem Entry.suffixAlphabet {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    Corridor [1,2,3,5,14,31] t h E := by
  intro x lo hi
  have uc := g.order.2.1
  by_cases atPivot : x<u
  · have k := g.pivot x (by omega) atPivot
    rcases k with k|k|k <;> simp [k]
  by_cases atStrict : x<c
  · rcases g.strict with eq|⟨w,r,rd,eq⟩
    · omega
    · have m := readIndex (x:=x) rd ⟨by omega,by omega⟩
      have b := Remaining.alphabet (.header r.toRoster) (t x) m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at b ⊢
      rcases b with b|b|b|b <;> simp [b]
  by_cases cNow:x=c
  · rw [cNow,g.cutoff]; simp
  · have some := g.right x (by omega) hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at some ⊢
    rcases some with q|q|q <;> simp [q]

theorem Entry.rodAlphabet {t : Tape} {h u c E : Int} (g : Entry t h u c E)
    (ordinary : t h=3) : Admitted t h E := by
  intro x lo hi
  have safe := (Entry.suffixAlphabet g) x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at safe ⊢
  rcases safe with k|k|k|k|k|k
  · simp [k]
  · simp [k]
  · simp [k]
  · simp [k]
  · simp [k]
  · have xg : x<u := by
      by_cases not:x<u
      · exact not
      exfalso
      have uc := g.order.2.1
      by_cases xStrict : x<c
      · rcases g.strict with eq|⟨w,r,rd,eq⟩
        · omega
        · have q := Remaining.alphabet (.header r.toRoster) (t x)
              (readIndex (x:=x) rd ⟨by omega,by omega⟩)
          rw [k] at q
          exact (by decide : ¬ 31∈([1,2,3,14]:List Nat)) q
      · by_cases xC:x=c
        · rw [xC,g.cutoff] at k; omega
        · have q := g.right x (by omega) hi
          rw [k] at q
          exact (by decide : ¬ 31∈([1,2,3]:List Nat)) q
    exact (g.noLateSuppression h x (by omega) lo xg ordinary k).elim

theorem entryReachInd (n : Nat) : ∀ (t : Tape) (h u c E : Int),
    (u-h).toNat=n → Entry t h u c E →
    ∃ E' v, Schedule c h E t E' v ∧ Lane v c E' := by
  refine Nat.strongRecOn n ?_
  intro n ih t h u c E sz g
  obtain ⟨hu,uc,ce⟩ := g.order
  by_cases noPivot:h=u
  · rw [noPivot]
    rcases g.strict with eq|⟨w,r,rd,length⟩
    · rw [←eq]
      exact ⟨E,t,.ready E t,eq.symm ▸ (Entry.lane g)⟩
    · exact strictReach (1::w).length (1::w) t u c E rfl length rd (.header r.toRoster) (Entry.lane g)
  have pos : h<u := by omega
  have less : (u-(h+1)).toNat<n := by omega
  rcases g.pivot h (by omega) pos with x|rr|z
  · obtain ⟨m,em⟩ := oldEnd (by omega : h≤c) ce
    let v := patch t E 2
    have new : Entry v (h+1) u c (E+1) :=
      (Entry.step g) pos (by intro x hx xc; simp [v,patch,show x≠E by omega]) ((Entry.lane g).append (by simp))
    obtain ⟨A,b,rest,good⟩ := ih _ less v (h+1) u c (E+1) rfl new
    have old := (Entry.suffixAlphabet g)
    have fresh := g.blank E (by omega)
    rw [em] at old fresh
    have ee : E+1=h+(m:Int)+2 := by omega
    rw [ee] at rest
    simp only [v,em] at rest
    rw [em]
    exact ⟨A,b,.copyX (by omega) x fresh old rest,good⟩
  · obtain ⟨m,em⟩ := oldEnd (by omega : h≤c) ce
    let v := patch t E 3
    have new : Entry v (h+1) u c (E+1) :=
      (Entry.step g) pos (by intro x hx xc; simp [v,patch,show x≠E by omega]) ((Entry.lane g).append (by simp))
    obtain ⟨A,b,rest,good⟩ := ih _ less v (h+1) u c (E+1) rfl new
    have old := (Entry.rodAlphabet g) rr
    have fresh := g.blank E (by omega)
    rw [em] at old fresh
    have ee : E+1=h+(m:Int)+2 := by omega
    rw [ee] at rest
    simp only [v,em] at rest
    rw [em]
    exact ⟨A,b,.copyR (by omega) rr fresh old rest,good⟩
  · let v := patch t h 3
    have lv : Lane v c E := (Entry.lane g).next (by omega)
      (by intro x lo hi; simp [v,patch,show x≠h by omega])
      (by intro x lo hi; omega)
      (by intro x hi; simp [v,patch,show x≠h by omega,g.blank x hi])
    have new : Entry v (h+1) u c E :=
      (Entry.step g) pos (by intro x hx xc; simp [v,patch,show x≠h by omega]) lv
    obtain ⟨A,b,rest,good⟩ := ih _ less v (h+1) u c E rfl new
    exact ⟨A,b,.skipR (by omega) z rest,good⟩

theorem entryReach {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    ∃ E' v, Schedule c h E t E' v ∧ Lane v c E' :=
  entryReachInd (u-h).toNat t h u c E rfl g

/-- Full physical advancement from admitted q23 to its actual canonical
    q19 graph cut. No word-level graph interpretation is used here. -/
theorem actualDonorToCut {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    ∃ E' v, ∃ n steps : Nat, E'=c+(n:Int)+1 ∧ Schedule c h E t E' v ∧ Lane v c E' ∧ 0<steps ∧
      Leg raw (C 23 h t) steps (C 19 E' (committed v c n)) [] ∧
      ∀ k<steps, Paid raw ((system raw 22).advance (C 23 h t) k) := by
  obtain ⟨E',v,p,lane⟩ := entryReach g
  obtain ⟨n,en⟩ := oldEnd (Int.le_refl c) lane.order
  have blank := lane.blank E' (by omega)
  have safe := lane.right
  rw [en] at p blank safe
  obtain ⟨k,pos,leg,rows⟩ := paidDonorToCut p lane.cutoff blank safe
  rw [←en] at p leg
  exact ⟨E',v,n,k,en,p,lane,pos,leg,rows⟩

#print axioms actualDonorToCut
#print axioms strictReach
#print axioms stampedRemainder
#print axioms narrow
end Z2DonorReach93Exact
