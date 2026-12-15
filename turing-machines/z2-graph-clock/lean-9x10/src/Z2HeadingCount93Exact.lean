import Z2DonorReach93Exact

namespace Z2HeadingCount93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact
open Z2DonorCredit93Exact Z2DonorLedger93Exact Z2HeaderWave93Exact Z2HeaderCaller93Exact
open Z2StrictHeader93Exact Z2DonorSchedule93Exact Z2DonorReach93Exact

def oneCount : List Nat → Nat
  | [] => 0
  | a::as => (if a=1 then 1 else 0)+oneCount as

def window (t : Tape) (h : Int) : Nat → List Nat
  | 0 => []
  | n+1 => t h :: window t (h+1) n

theorem winLen (t : Tape) (h : Int) (n : Nat) : (window t h n).length=n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [window,ih]

theorem winMeet (t : Tape) (h : Int) (a b : Nat) :
    window t h (a+b) = window t h a ++ window t (h+(a:Int)) b := by
  induction a generalizing h with
  | zero => simp [window]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [window,ih,show h+1+(a:Int)=h+((a+1:Nat):Int) by omega]

theorem winOfRead {t : Tape} {h : Int} {w : List Nat} (r : Reads t h w) :
    window t h w.length=w := by
  induction w generalizing h with
  | nil => rfl
  | cons a as ih =>
    change t h :: window t (h+1) as.length = _
    rw [headRead r,ih (tailRead r)]

theorem winExt {t t' : Tape} {h : Int} {n : Nat}
    (eq : ∀ x,h≤x→x<h+(n:Int)→t x=t' x) :
    window t h n=window t' h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [window,List.cons.injEq]
    exact ⟨eq h (by omega) (by omega),ih (fun x lo hi => eq x (by omega) (by omega))⟩

theorem countAppend (u v : List Nat) : oneCount (u++v)=oneCount u+oneCount v := by
  induction u with
  | nil => simp [oneCount]
  | cons a u ih => simp [oneCount,ih,Nat.add_assoc]

theorem countEmpty {t : Tape} {h : Int} {n : Nat}
    (none : ∀ x,h≤x→x<h+(n:Int)→t x≠1) :
    oneCount (window t h n)=0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [window,oneCount,if_neg (none h (by omega) (by omega)),Nat.zero_add]
    exact ih (fun x lo hi=>none x (by omega) (by omega))

theorem stepOne {m s : Mode} {x y : Nat} (p : rule m x=some (y,s)) :
    (if y=1 then 1 else 0)=(if x=1 then 1 else 0) := by
  cases m <;> by_cases a:x=1 <;> by_cases b:x=2 <;> by_cases c:x=3 <;>
    by_cases d:x=14 <;> simp [rule,a,b,c,d] at p <;>
    rcases p with ⟨rfl,rfl⟩ <;> (try subst x) <;> decide

theorem passCount {m s : Mode} {w v : List Nat} (p : pass m w=some (s,v)) :
    oneCount v=oneCount w := by
  induction w generalizing m s v with
  | nil =>
    simp only [pass,Option.some.injEq,Prod.mk.injEq] at p
    rcases p with ⟨rfl,rfl⟩
    rfl
  | cons x w ih =>
    cases a : rule m x with
    | none => simp [pass,a] at p
    | some b =>
      obtain ⟨y,j⟩ := b
      cases z : pass j w with
      | none => simp [pass,a,z] at p
      | some b =>
        obtain ⟨j',ys⟩ := b
        simp [pass,a,z] at p
        rcases p with ⟨rfl,rfl⟩
        simp only [oneCount,stepOne a,ih z]

theorem headsCount (t : Tape) (h : Int) (n : Nat) :
    (headings t h n).length=oneCount (window t (h+1) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=n+1 by rfl,winMeet,countAppend]
    rw [←ih]
    have e : h+1+(n:Int)=h+(n:Int)+1 := by omega
    rw [e]
    by_cases at1:t (h+(n:Int)+1)=1 <;>
      simp [headings,window,oneCount,at1,Nat.add_comm]

def Count (t : Tape) (h E : Int) := oneCount (window t h (E-h).toNat)

theorem countNotHead {t : Tape} {h E : Int} (ge : h<E) (not : t h≠1) :
    Count t h E=Count t (h+1) E := by
  unfold Count
  have e : (E-h).toNat=(E-(h+1)).toNat+1 := by omega
  rw [e]
  simp only [window,oneCount,if_neg not,Nat.zero_add]

theorem countFollow {t v : Tape} {h E E' : Int} (lo : h≤E) (step : E≤E')
    (old : ∀ x,h≤x→x<E→v x=t x)
    (fresh : ∀ x,E≤x→x<E'→v x≠1) : Count v h E'=Count t h E := by
  unfold Count
  have splitLen : (E'-h).toNat=(E-h).toNat+(E'-E).toNat := by omega
  rw [splitLen,winMeet,countAppend]
  have e : h+((E-h).toNat:Int)=E := by omega
  rw [e,countEmpty (t:=v) (h:=E) (n:=(E'-E).toNat) (by
        intro x lo hi; exact fresh x lo (by omega))]
  simp only [Nat.add_zero]
  rw [winExt (t:=v) (t':=t) (h:=h) (n:=(E-h).toNat) (by
        intro x lo hi; exact old x lo (by omega))]

theorem countHeadings (t : Tape) (h : Int) (n : Nat) (atH : t h≠1) :
    Count t h (h+(n:Int)+1)=(headings t h n).length := by
  rw [countNotHead (by omega) atH,headsCount]
  have eq : (h+(n:Int)+1-(h+1)).toNat=n := by omega
  simp [Count,eq]

theorem countSimpleAppend {t : Tape} {h E : Int} (ok : h<E) (source : t h≠1)
    (a : Nat) (not : a≠1) :
    Count (patch t E a) (h+1) (E+1)=Count t h E := by
  rw [countNotHead ok source]
  apply countFollow (by omega : h+1≤E) (by omega : E≤E+1)
  · intro x lo hi; simp [patch,show x≠E by omega]
  · intro x lo hi; have eq : x=E := by omega
    simpa [patch,eq] using not

theorem countCredit {t : Tape} {h : Int} {n : Nat} (source : t h=14) :
    Count (creditedOutput t h n) (h+1) (h+(n:Int)+3+((headings t h n).length:Int)) =
      Count t h (h+(n:Int)+1) := by
  let E := h+(n:Int)+1
  let U := h+(n:Int)+3+((headings t h n).length:Int)
  rw [countNotHead (show h<E by dsimp [E]; omega) (by omega)]
  change Count (creditedOutput t h n) (h+1) U=Count t (h+1) E
  apply countFollow (by dsimp [E]; omega : h+1≤E) (by dsimp [E,U]; omega : E≤U)
  · intro x lo hi
    change (if x=h then 2 else if E≤x ∧ x<U then 2 else t x)=t x
    rw [if_neg (show x≠h by omega),if_neg (show ¬ (E≤x ∧ x<U) by omega)]
  · intro x lo hi
    change (if x=h then 2 else if E≤x ∧ x<U then 2 else t x)≠1
    rw [if_neg (show x≠h by dsimp [E] at lo; omega),if_pos ⟨lo,hi⟩]
    decide

theorem countSplit (t : Tape) {h a E : Int} (lo : h≤a) (hi : a≤E) :
    Count t h E=Count t h a+Count t a E := by
  have siz : (E-h).toNat=(a-h).toNat+(E-a).toNat := by omega
  have eq : h+((a-h).toNat:Int)=a := by omega
  unfold Count
  rw [siz,winMeet,countAppend,eq]

theorem countRead {t : Tape} {h c : Int} {w : List Nat} (r : Reads t h w)
    (eq : c=h+(w.length:Int)) : Count t h c=oneCount w := by
  have l : (c-h).toNat=w.length := by omega
  unfold Count
  rw [l,winOfRead r]

theorem closeRest {t : Tape} {h E : Int} {xs out : List Nat} {f : Bool}
    (rd : Reads t (h+1) xs) (p : pass .first xs=some (modeOf f,3::out))
    (order : h+1+(xs.length:Int)<E) :
    Reads (closeTape (overlay (patch t h 7) (h+1) (3::out)) h E) (h+2) out := by
  have len := (passExact t (h+1) .first _ xs (3::out) rd p).1
  intro i hi
  let x := h+2+(i:Int)
  have ex : x<E := by dsimp [x]; simp at len; omega
  have near : x=h+1+((i+1:Nat):Int) := by dsimp [x]; omega
  have b := overlayAt (patch t h 7) (h+1) (3::out) (i:=i+1) (by simp; omega)
  rw [←near] at b
  change closeTape (overlay (patch t h 7) (h+1) (3::out)) h E x = out[i]
  simpa [closeTape,patch,show x≠h by dsimp [x]; omega,show x≠h+1 by dsimp [x]; omega,
         show x≠E by omega,show x≠E+1 by omega] using b

theorem headerCount {t : Tape} {h c E : Int} {w out : List Nat} {f : Bool}
    (rd : Reads t (h+1) w) (op : pass .first w=some (modeOf f,out))
    (st : Stamped out) (b : t h=1) (cle : c<E) (cAt : c=h+1+(w.length:Int)) :
    Count (closeTape (overlay (patch t h 7) (h+1) out) h E) (h+2) (E+2) =
      Count t h E := by
  obtain ⟨rest,eq⟩ := stampedFirst st
  subst out
  let u := closeTape (overlay (patch t h 7) (h+1) (3::rest)) h E
  have len := (passExact t (h+1) .first _ w (3::rest) rd op).1
  have left : h+2≤c := by simp at len; omega
  have right : c=h+2+(rest.length:Int) := by simp at len; omega
  have ru : Reads u (h+2) rest := closeRest rd op (by omega)
  have middle : Count u c E=Count t c E := by
    apply countFollow (by omega : c≤E) (by omega : E≤E)
    · intro x lo hi
      have uh : overlay (patch t h 7) (h+1) (3::rest) x=t x := by
        rw [overlayOutside _ _ _ _ (Or.inr (by rw [len,←cAt]; exact lo))]
        simp [patch,show x≠h by omega]
      simp [u,closeTape,patch,show x≠h by omega,show x≠h+1 by omega,show x≠E by omega,
        show x≠E+1 by omega,uh]
    · intro x lo hi; omega
  have first : Count t h (h+1)=1 := by
    have aux : (h+1-h).toNat=1 := by omega
    simp [Count,aux,window,oneCount,b]
  have last : Count u E (E+2)=1 := by
    have aux : (E+2-E).toNat=2 := by omega
    simp [Count,aux,window,oneCount,u,closeTape,patch,show E≠h by omega,
      show E≠h+1 by omega,show E≠E+1 by omega,show E+1≠h by omega,
      show E+1≠h+1 by omega]
  have pc := passCount op
  have matchWords : oneCount rest=oneCount w := by simpa [oneCount] using pc
  rw [countSplit u left (by omega : c≤E+2),countSplit u (by omega : c≤E) (by omega : E≤E+2),
    countRead ru right,middle,last]
  rw [countSplit t (by omega : h≤h+1) (by omega : h+1≤E),first,
    countSplit t (by omega : h+1≤c) (by omega : c≤E),countRead rd cAt]
  omega

theorem countSkip {t : Tape} {h E : Int} (read : t h=31) :
    Count (patch t h 3) (h+1) E=Count t h E := by
  by_cases more : h<E
  · rw [countNotHead more (by omega)]
    exact countFollow (by omega) (by omega)
      (by intro x lo hi; simp [patch,show x≠h by omega])
      (by intro x lo hi; omega)
  · have z0 : (E-h).toNat=0 := by omega
    have z1 : (E-(h+1)).toNat=0 := by omega
    simp [Count,z0,z1,window]

/-- As q23 advances through old donor letters, every retired heading1 is
    replaced by exactly one clone heading1, and no other operation changes
    the live count. This includes the credited q27 roundtrip. -/
theorem scheduleCount {last h E E' : Int} {t v : Tape}
    (p : Schedule last h E t E' v) : Count t h E=Count v last E' := by
  induction p with
  | ready => rfl
  | skipR _ ink _ ih => exact (countSkip ink).symm.trans ih
  | @copyX h E' t result n _ ink _ _ _ ih =>
    have k := countSimpleAppend (t:=t) (h:=h) (E:=h+(n:Int)+1) (by omega) (by omega) 2 (by decide)
    rw [show h+(n:Int)+1+1=h+(n:Int)+2 by omega] at k
    exact k.symm.trans ih
  | @copyR h E' t result n _ ink _ _ _ ih =>
    have k := countSimpleAppend (t:=t) (h:=h) (E:=h+(n:Int)+1) (by omega) (by omega) 3 (by decide)
    rw [show h+(n:Int)+1+1=h+(n:Int)+2 by omega] at k
    exact k.symm.trans ih
  | credit _ ink _ _ _ ih => exact (countCredit ink).symm.trans ih
  | @header h w out E' t result f tailLen atLast ink lastInk roster reading op right blank _ ih =>
    obtain ⟨f',o,ok,ss⟩ := rosterPass roster
    have outEq : o=out := congrArg Prod.snd (Option.some.inj (ok.symm.trans op))
    subst o
    have hcount := headerCount reading op ss ink (by omega : last<last+(tailLen:Int)+1) atLast
    change Count (closeTape (overlay (patch t h 7) (h+1) out) h (last+(tailLen:Int)+1))
      (h+2) (last+(tailLen:Int)+1+2)=Count t h (last+(tailLen:Int)+1) at hcount
    rw [show last+(tailLen:Int)+1+2=last+(tailLen:Int)+3 by omega] at hcount
    exact hcount.symm.trans ih

theorem countNone {t : Tape} {h E : Int}
    (g : ∀ x,h≤x→x<E→t x≠1) : Count t h E=0 := by
  unfold Count
  apply countEmpty
  intro x lo hi
  exact g x lo (by omega)

theorem countHeaderCell {t : Tape} {h u : Int} (lt : h<u) (header : t h=1)
    (body : ∀ x,h<x→x<u→t x≠1) : Count t h u=1 := by
  rw [countSplit t (by omega : h≤h+1) (by omega : h+1≤u),
    countNone (fun x hx xu=>body x (by omega) xu)]
  unfold Count
  have aux : (h+1-h).toNat=1 := by omega
  simp [aux,window,oneCount,header]

def ranges (k r j : Nat) : Prop := k≤j ∧ j<k+r

theorem indexedLe (addr : Nat → Int) (k r : Nat)
    (spacing : ∀j,ranges k r j→addr j<addr (j+1)) : addr k≤addr (k+r) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have a := spacing k (by unfold ranges; omega)
    have b := ih (k+1) (fun j hj=>spacing j (by unfold ranges at *; omega))
    rw [show k+1+r=k+(r+1) by omega] at b
    exact Int.le_trans (Int.le_of_lt a) b

/-- Right-stock coordinates are frozen at entry. Each exact interval of
    the ordered strict roster contributes one and only one old heading. -/
theorem countIndexed (t : Tape) (addr : Nat → Int) (k r : Nat)
    (spacing : ∀ j,ranges k r j → addr j<addr (j+1))
    (head : ∀ j,ranges k r j → t (addr j)=1)
    (body : ∀ j,ranges k r j → ∀ x,addr j<x→x<addr (j+1)→t x≠1) :
    Count t (addr k) (addr (k+r))=r := by
  induction r generalizing k with
  | zero => simp [Count,window,oneCount]
  | succ r ih =>
    have order : addr (k+1)≤addr (k+(r+1)) := by
      have a := indexedLe addr (k+1) r (fun j hj => spacing j (by unfold ranges at *; omega))
      rwa [show k+1+r=k+(r+1) by omega] at a
    have s : ranges k (r+1) k := by unfold ranges; omega
    have one : Count t (addr k) (addr (k+1))=1 :=
      countHeaderCell (spacing k s) (head k s) (body k s)
    have rest := ih (k+1) (fun j o=>spacing j (by unfold ranges at *; omega))
      (fun j o=>head j (by unfold ranges at *; omega)) (fun j o=>body j (by unfold ranges at *; omega))
    have ee : k+1+r=k+(r+1) := by omega
    rw [ee] at rest
    rw [countSplit t (Int.le_of_lt (spacing k s)) order,one,rest]
    omega

#print axioms countIndexed
#print axioms scheduleCount
#print axioms headerCount
#print axioms countCredit
#print axioms headsCount
#print axioms passCount
end Z2HeadingCount93Exact
