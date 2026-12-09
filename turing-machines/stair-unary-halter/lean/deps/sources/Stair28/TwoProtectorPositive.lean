import Stair28.TwoProtectorFlights

namespace Stair28.TwoProtectorPositive
open TMLib.Generic
open Geometry (LR)
open TwoProtectorReturn TwoProtectorRestart TwoProtectorCut TwoProtectorFlights
set_option autoImplicit false

private def state6 (q : State) : Q := if q = HIGH then 2 else Fin.ofNat 6 q.val

/-- Use the already proved original symbolic itinerary syntax, but
execute exactly the paid target after interpreting each stable cut. -/
def liftZ (z : Z) : C6 := view (state6 z.state) z
abbrev P6 (a : Z) (word : List Bool) (b : Z) : Prop := Path6 (liftZ a) word (liftZ b)

namespace P6
theorem done (z : Z) : P6 z [] z := Path6.done _
theorem append {a b c : Z} {u v : List Bool} (p : P6 a u b) (q : P6 b v c) :
    P6 a (u++v) c := Path6.append p q
end P6

theorem salvage_stable (D : List Ink) (d : Data D) : D.map Salvage = D := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
    have hx : Salvage x = x := by
      rcases d x (by simp) with rfl|rfl <;> rfl
    simp [hx,ih (fun a ha => d a (by simp [ha]))]

theorem seek6 (h : Int) (n : Nat) (l r : List Ink) :
    P6 ⟨RESTORE,h,l,run X n ++ P::r⟩ (off (n+1))
      (LAt FETCH (h+n-1) (run X n ++ l) (P::r)) := by
  have scan := rightRun 5 X X h n l (P::r) rfl
  have arm : Path6 (atR 5 (h+n) (run X n++l) (P::r)) [false]
      (atL 0 (h+n-1) (run X n++l) (P::r)) :=
    Path6.then_L (q:=5) (q':=0) (x:=P) (w:=P) rfl (.done _)
  have hh : off n ++ [false] = off (n+1) := by rw [←off_sum]; rfl
  have both := scan.append arm
  rw [hh] at both
  exact both

theorem funded6 (h : Int) (D bank r : List Ink) (x : Ink)
    (hx : x=X ∨ x=P) (d : Data D) :
    P6 ⟨FETCH,h,D++B::bank,x::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++x::bank) (x::r)) := by
  have path := low6 h D bank r x B x hx
    (fun y hy => (d y hy).elim Or.inl (fun z => Or.inr (Or.inl z)))
    (by rcases hx with rfl|rfl <;> rfl)
  rw [salvage_stable D d] at path
  exact path

theorem unfunded6 (h : Int) (D bank r : List Ink) (x : Ink)
    (hx : x=X ∨ x=P) (d : Data D) :
    P6 ⟨FETCH,h,D++G::bank,x::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++EmptyPay x::bank) (x::r)) := by
  have path := low6 h D bank r x G (EmptyPay x) hx
    (fun y hy => (d y hy).elim Or.inl (fun z => Or.inr (Or.inl z)))
    (by rcases hx with rfl|rfl <;> rfl)
  rw [salvage_stable D d] at path
  exact path

theorem compare_pay6 (h : Int) (D past r : List Ink) (d : Data D) :
    P6 ⟨FETCH,h,D++O::past,X::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++X::past) (X::r)) := by
  have path := low6 h D past r X O X (Or.inl rfl)
    (fun y hy => (d y hy).elim Or.inl (fun z => Or.inr (Or.inl z))) rfl
  rw [salvage_stable D d] at path
  exact path

theorem low_turn6 (h : Int) (D bank r : List Ink) (d : ∀ x ∈ D,x=X∨x=P∨x=O) :
    P6 ⟨FETCH,h,D++E::bank,P::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D.map Salvage ++ P::bank) (P::r)) :=
  low6 h D bank r P E P (Or.inr rfl)
    (fun y hy => (d y hy).elim Or.inl (fun z => z.elim
      (fun eq => Or.inr (Or.inl eq)) (fun eq => Or.inr (Or.inr ⟨rfl,eq⟩)))) rfl

theorem high_turn6 (h : Int) (c : Nat) (D bank r : List Ink) (d : Data D) :
    P6 ⟨FETCH,h,D++E::bank,X::run X c++P::r⟩ (off (2*D.length+c+4))
      ⟨RESTORE,h+c+2,P::run O c++X::D++E::bank,r⟩ :=
  high6 h c D bank r d

theorem compare_batch6 (h : Int) (k n lenders units : Nat) (past r : List Ink) :
    P6 (LAt FETCH h (run X (n+units) ++ P::run X k ++ run O (n+lenders) ++ past) r)
      (off (testedCost k units n))
      (LAt FETCH (h-n) (run X units ++ P::run X (k+n) ++ run O lenders ++ past) (run X n++r)) := by
  induction n generalizing h k r with
  | zero =>
    simpa [testedCost] using
      P6.done (LAt FETCH h (run X units ++ P::run X k ++ run O lenders ++ past) r)
  | succ n ih =>
    let D := run X (n+units) ++ P::run X k
    have d : Data D := data_append.mpr ⟨data_run_X _,data_cons_P (data_run_X _)⟩
    have p := compare_pay6 h D (run O (n+lenders)++past) r d
    have next := ih (h-1) (k+1) (X::r)
    have eq1 : D++X::(run O (n+lenders)++past) =
        run X (n+units) ++ P::run X (k+1) ++ run O (n+lenders) ++ past := by
      dsimp [D]
      simp only [List.append_assoc,List.cons_append,run_X_snoc]
    have next' : P6 (LAt FETCH (h-1) (D++X::(run O (n+lenders)++past)) (X::r))
        (off (testedCost (k+1) units n))
        (LAt FETCH (h-((n+1:Nat):Int))
          (run X units ++ P::run X (k+(n+1)) ++ run O lenders ++ past) (run X (n+1)++r)) := by
      have hh : h-1-(n:Int)=h-((n+1:Nat):Int) := by omega
      have hk : k+1+n=k+(n+1) := by omega
      simpa only [hh,hk,run_X_snoc,←eq1] using next
    have done := p.append next'
    have width : 2*D.length+3=2*(n+1+units+k)+3 := by simp [D]; omega
    have jump (m : Nat) : n+1+m=n+m+1 := by omega
    simpa only [D,width,off_sum,testedCost,jump,run_succ,lat_cons,List.append_assoc,List.cons_append] using done

theorem paid_path6 (h : Int) (n : Nat) (q r pad : List Ink)
    (d : Data q) (nonempty : q ≠ []) :
    P6 (LAt FETCH h (q ++ run B n ++ pad) r) (off (n*(2*q.length+1)))
      (LAt FETCH (h-n) ((paid n q).1 ++ pad) ((paid n q).2 ++ r)) := by
  induction n generalizing h q r with
  | zero => simpa [paid] using P6.done (LAt FETCH h (q++pad) r)
  | succ n ih =>
    cases q with
    | nil => exact False.elim (nonempty rfl)
    | cons x xs =>
      obtain ⟨hx,hd⟩ := data_cons.mp d
      have p := funded6 h xs (run B n ++ pad) r x hx hd
      have dn : Data (xs++[x]) := rotate_data (x::xs) d
      have nn : xs++[x] ≠ [] := by simp
      have pn := ih (h-1) (xs++[x]) (x::r) dn nn
      have pn' :
          P6 (LAt FETCH (h-1) (xs++x::(run B n ++ pad)) (x::r))
            (off (n*(2*(x::xs).length+1)))
            (LAt FETCH (h-(n+1)) ((paid n (xs++[x])).1 ++ pad)
              (((paid n (xs++[x])).2++[x])++r)) := by
        have hh : h-1-(n:Int)=h-(n+1) := by omega
        simpa [hh,List.append_assoc] using pn
      have total := p.append pn'
      have eq : 2*xs.length+3+n*(2*(x::xs).length+1) = (n+1)*(2*(x::xs).length+1) := by
        rw [Nat.add_mul]
        simp
        omega
      simpa only [paid,run_succ,List.cons_append,List.append_assoc,off_sum,eq,lat_cons, show ((n+1:Nat):Int) = (n:Int)+1 by omega] using total


theorem consume_zeros6 (h : Int) (n k : Nat) (r : List Ink) :
    P6 (LAt FETCH h (run P n ++ run G (k+1)) r) (off (zeroTailCost n))
      (LAt FETCH (h-n) (run G (k+1)) (run P n ++ r)) := by
  induction n generalizing h r with
  | zero => simpa [zeroTailCost] using P6.done (LAt FETCH h (run G (k+1)) r)
  | succ n ih =>
    have p := unfunded6 h (run P n) (run G k) r P (Or.inr rfl) (data_zeros n)
    have next := ih (h-1) (P::r)
    have hh : h-1-(n:Int)=h-(n+1) := by omega
    rw [hh] at next
    have next' : P6 (LAt FETCH (h-1) (run P n ++ EmptyPay P::run G k) (P::r))
        (off (zeroTailCost n)) (LAt FETCH (h-(n+1)) (run G (k+1)) (run P n ++ P::r)) :=
      next
    have all := p.append next'
    have hr : run P n ++ P::r = run P (n+1) ++ r := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun w => w++r) (run_snoc P n)
    have hc : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    simpa only [lat_cons,run_len,off_sum,zeroTailCost,hr,hc,run_succ,List.cons_append] using all

theorem unpaid_path6 (h : Int) (q r : List Ink) (m k : Nat) (d : Data q) :
    P6 (LAt FETCH h (q ++ run P m ++ run G (xcount q+k+1)) r)
      (off (unpaidCost q m))
      (LAt FETCH (h-q.length-((m+xcount q:Nat):Int)) (run G (k+1))
        (run P (m+xcount q) ++ q.reverse ++ r)) := by
  induction q generalizing h r m with
  | nil => simpa [unpaidCost] using consume_zeros6 h m k r
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := data_cons.mp d
    rcases hx with rfl|rfl
    · have ib : xcount xs+1+k = (xcount xs+k)+1 := by omega
      have p := unfunded6 h (xs++run P m) (run G (xcount xs+1+k)) r X (Or.inl rfl)
        (data_append.mpr ⟨hd,data_zeros m⟩)
      have next := ih (h-1) (X::r) (m+1) hd
      have a : xs ++ run P m ++ EmptyPay X::run G (xcount xs+1+k) =
          xs ++ run P (m+1) ++ run G (xcount xs+k+1) := by
        have u : run P m ++ P :: run G (xcount xs+k+1) =
            run P (m+1) ++ run G (xcount xs+k+1) := by
          simpa only [List.append_assoc,List.singleton_append,run_succ] using
            congrArg (fun w => w ++ run G (xcount xs+k+1)) (run_snoc P m)
        simp only [show EmptyPay X = P by rfl, ib, List.append_assoc, u]
      have tail :
        P6 (LAt FETCH (h-1) (xs ++ run P m ++ EmptyPay X::run G (xcount xs+1+k)) (X::r))
          (off (unpaidCost xs (m+1)))
          (LAt FETCH (h-1-xs.length-((m+1+xcount xs:Nat):Int)) (run G (k+1))
             (run P (m+1+xcount xs) ++ xs.reverse ++ X::r)) := by
        simpa only [a,List.append_assoc] using next
      have all := p.append tail
      have num : m+1+xcount xs=m+(xcount xs+1) := by omega
      have head : h-1-(xs.length:Int)-((m+1+xcount xs:Nat):Int) =
          h-((X::xs).length:Int)-((m+(xcount xs+1):Nat):Int) := by simp; omega
      rw [head,num] at all
      simpa only [lat_cons,off_sum,run_succ,unpaidCost,xcount_X,if_pos rfl,if_true,List.nil_append,
        List.length_append,run_len,List.cons_append,List.reverse_cons,List.append_assoc,
        List.singleton_append] using all
    · have p := unfunded6 h (xs++run P m) (run G (xcount xs+k)) r P (Or.inr rfl)
        (data_append.mpr ⟨hd,data_zeros m⟩)
      have next := ih (h-1) (P::r) m hd
      have tail :
        P6 (LAt FETCH (h-1) (xs ++ run P m ++ EmptyPay P::run G (xcount xs+k)) (P::r))
          (off (unpaidCost xs m))
          (LAt FETCH (h-1-xs.length-((m+xcount xs:Nat):Int)) (run G (k+1))
             (run P (m+xcount xs) ++ xs.reverse ++ P::r)) := by
        simpa only [run_succ,List.append_assoc, show EmptyPay P = G by rfl] using next
      have all := p.append tail
      have head : h-1-(xs.length:Int)-((m+xcount xs:Nat):Int) =
          h-((P::xs).length:Int)-((m+xcount xs:Nat):Int) := by simp; omega
      rw [head] at all
      simpa only [lat_cons,off_sum,run_succ,unpaidCost,xcount_P,if_neg (show P≠X by decide),
        Nat.add_zero,List.nil_append,List.length_append,run_len,List.cons_append,List.reverse_cons,List.append_assoc,
        List.singleton_append] using all

theorem exit_sound6 (c k : Nat) (h : Int) (past bank : List Ink) (ds : List Nat) (e : Exit)
    (dp : Data past) (he : exit c k past ds = some e) :
    Data e.queue ∧ e.queue ≠ [] ∧
    P6 ⟨RESTORE,h,P::run X k++run O c++past++E::bank,blocks ds⟩ (off e.ticks)
      (LAt FETCH (h+e.shift) (e.queue++bank) e.rest) := by
  induction ds generalizing k h past e with
  | nil => simp [exit] at he
  | cons d ds ih =>
    let lender := P::run X k++run O c++past++E::bank
    have seek := seek6 h d lender (blocks ds)
    by_cases ok : d≤c
    · let pre := run X (k+d) ++ run O (c-d) ++ past
      have z : d+(c-d)=c := by omega
      have tests := compare_batch6 (h+d-1) k d (c-d) 0 (past++E::bank) (P::blocks ds)
      have hh : h+(d:Int)-1-d=h-1 := by omega
      have tests' :
        P6 (LAt FETCH (h+d-1) (run X d++lender) (P::blocks ds)) (off (testedCost k 0 d))
          ⟨FETCH,h-1,pre++E::bank,P::run X d++P::blocks ds⟩ := by
        simpa only [hh,z,pre,lender,Nat.add_zero,run_zero,List.nil_append,lat_cons,
          List.append_assoc,List.cons_append] using tests
      have prep : ∀ x ∈ pre, x=X∨x=P∨x=O := by
        intro x hx
        dsimp [pre] at hx
        rcases List.mem_append.mp hx with hx|hx
        · rcases List.mem_append.mp hx with hx|hx
          · exact Or.inl (run_mem hx)
          · exact Or.inr (Or.inr (run_mem hx))
        · rcases dp x hx with hh|hh
          · exact Or.inl hh
          · exact Or.inr (Or.inl hh)
      have finish := low_turn6 (h-1) pre bank (run X d++P::blocks ds) prep
      have hm : pre.map Salvage=run X (k+c)++past := by
        simpa only [pre,show k+d+(c-d)=k+c by omega] using salvage_runs (k+d) (c-d) past dp
      have sz : pre.length=(run X (k+c)++past).length := by
        simp only [pre,List.length_append,run_len]
        omega
      have endh : h-1-1=h+(-2) := by omega
      rw [endh,hm,sz] at finish
      have complete := (seek.append tests').append finish
      simp only [exit,ok,if_true,Option.some.injEq] at he
      subst e
      refine ⟨data_append.mpr ⟨data_append.mpr ⟨data_run_X _,dp⟩,data_cons_P data_nil⟩,
        by simp,?_⟩
      simpa only [off_sum,lender,blocks,List.append_assoc,List.cons_append,List.singleton_append,
        List.nil_append] using complete
    · let t := d-c-1
      let old := P::run X (k+c)++past
      let newPast := run X (t+1)++old
      cases hit : exit c 0 newPast ds with
      | none =>
        simp only [exit,ok,if_false,← show t=d-c-1 by rfl, ← show old=P::run X (k+c)++past by rfl,
          ← show newPast=run X (t+1)++old by rfl,hit,Option.map] at he
        cases he
      | some f =>
        have describe : e = ⟨(d:Int)+1+f.shift,
            (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+f.ticks,f.queue,f.rest⟩ := by
          simpa only [exit,ok,if_false,← show t=d-c-1 by rfl,
            ← show old=P::run X (k+c)++past by rfl,← show newPast=run X (t+1)++old by rfl,
            hit,Option.map,Option.some.injEq,eq_comm] using he
        subst e
        have size : c+(t+1)=d := by dsimp [t]; omega
        have hh : h+(d:Int)-1-c=h+t := by dsimp [t]; omega
        have tests := compare_batch6 (h+d-1) k c 0 (t+1) (past++E::bank) (P::blocks ds)
        have tests' :
          P6 (LAt FETCH (h+d-1) (run X d++lender) (P::blocks ds))
            (off (testedCost k (t+1) c))
            ⟨FETCH,h+t,(run X t++old)++E::bank,X::run X c++P::blocks ds⟩ := by
          simpa only [hh,size,old,lender,Nat.add_zero,run_zero,run_succ,List.nil_append,lat_cons,
            List.append_assoc,List.cons_append] using tests
        have dataOld : Data old := data_cons_P (data_append.mpr ⟨data_run_X _,dp⟩)
        have raise := high_turn6 (h+t) c (run X t++old) bank (blocks ds)
            (data_append.mpr ⟨data_run_X _,dataOld⟩)
        have hr : h+(t:Int)+c+2=h+d+1 := by dsimp [t]; omega
        rw [hr] at raise
        have origLen : (run X t++old).length=t+old.length := by simp only [List.length_append,run_len]
        rw [origLen] at raise
        have sn : Data newPast := data_append.mpr ⟨data_run_X _,dataOld⟩
        obtain ⟨df,nf,pf⟩ := ih 0 (h+d+1) newPast f sn hit
        have next :
          P6 ⟨RESTORE,h+d+1,P::run O c++X::(run X t++old)++E::bank,blocks ds⟩
            (off f.ticks) (LAt FETCH (h+(d+1+f.shift)) (f.queue++bank) f.rest) := by
          simpa only [newPast,run_zero,List.nil_append,run_succ,List.cons_append,List.append_assoc,Int.add_assoc] using pf
        have raise' :
          P6 ⟨FETCH,h+t,(run X t++old)++E::bank,X::run X c++P::blocks ds⟩ (off (2*(t+old.length)+c+4))
            ⟨RESTORE,h+d+1,P::run O c++X::(run X t++old)++E::bank,blocks ds⟩ := by
          simpa only [List.append_assoc,List.cons_append] using raise
        refine ⟨df,nf,?_⟩
        have all := ((seek.append tests').append raise').append next
        simpa only [blocks,lender,off_sum,List.append_assoc,List.cons_append] using all

theorem strip_bridge (h : Int) (z c : Nat) (r pad : List Ink) :
    P6 ⟨FETCH,h,pad,G::run P z++run X (c+1)++P::r⟩ (off (z+c+3))
      ⟨RESTORE,h+z+c+3,P::run O c++E::(run B (z+1)++pad),r⟩ :=
  strip6 h z c r pad

theorem positive_path6 (h : Int) (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    P6
      ⟨FETCH,h,run G (xcount e.queue+1),G::run P z ++ run X (c+1) ++ P::blocks (ds++[0])⟩
      (off (positiveTicks z c e))
      ⟨FETCH,h-1-xcount e.queue,[],G::positiveTape z e⟩ := by
  let pad := run G (xcount e.queue+1)
  let ch : Int := h+z+c+3
  let r := blocks (ds++[0])
  let f := paid (z+1) e.queue
  have init := strip_bridge h z c r pad
  obtain ⟨dataQ,nonQ,compare⟩ :=
    exit_sound6 c 0 ch [] (run B (z+1) ++ pad) (ds++[0]) e data_nil he
  have compare' : P6 ⟨RESTORE,ch,P::run O c ++ E::(run B (z+1) ++ pad),r⟩
      (off e.ticks)
      (LAt FETCH (ch+e.shift) (e.queue ++ run B (z+1) ++ pad) e.rest) := by
    simpa only [run_zero,List.nil_append,List.append_nil, List.append_assoc, List.cons_append] using compare
  have debt := paid_path6 (ch+e.shift) (z+1) e.queue e.rest pad dataQ nonQ
  have free := unpaid_path6 ((ch+e.shift)-((z+1:Nat):Int)) f.1 (f.2++e.rest) 0 0 (paid_data _ _ dataQ)
  have g := exit_geometry c 0 [] (ds++[0]) e he
  simp only [List.length_nil,Int.zero_add,Int.natCast_zero,Int.add_zero] at g
  have h1 : ch+e.shift-((z+1:Nat):Int)-(f.1.length:Int)-xcount e.queue=h-1-xcount e.queue := by
    simp only [f,paid_len]
    dsimp [ch]
    omega
  simp only [Nat.zero_add,show xcount f.1 = xcount e.queue from paid_count _ _] at free
  rw [h1] at free
  have tail : P6
      (LAt FETCH (ch+e.shift-((z+1:Nat):Int)) (f.1 ++ pad) (f.2 ++ e.rest))
      (off (unpaidCost f.1 0)) ⟨FETCH,h-1-xcount e.queue,[],G::positiveTape z e⟩ := by
    simpa only [Nat.add_zero,f,pad,run_zero,
      List.append_nil, run_succ,lat_cons,List.append_assoc,positiveTape] using free
  have start := (init.append compare').append debt
  have result := start.append tail
  simpa only [off_sum,positiveTicks,r,pad,f,List.append_assoc,List.cons_append] using result


theorem blankPad6 (h : Int) (w : List Ink) (n : Nat) :
    atR 0 h (run G n) w = atR 0 h [] w := by
  have eq := congrArg Config.tape (blankPadView FETCH h w n)
  exact congrArg (fun tape => Config.mk (some (0:Q)) h (fun x => shade (tape x))) eq

/-- The entire structurally licensed positive cut, including all high
promotions, true low commit, paid rotations, and unpaid retirement. -/
theorem positive_literal6 (h : Int) (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    let input := atR 0 h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))
    let final := atR 0 (h-1-xcount e.queue) [] (G::positiveTape z e)
    target.advance (positiveTicks z c e) input = final ∧
      ∀ i < positiveTicks z c e, (target.step (target.advance i input)).2.beep = false := by
  dsimp
  have p := positive_path6 h z c ds e he
  have v := (Path6.exec p).1
  change target.advance (off (positiveTicks z c e)).length
      (atR 0 h (run G (xcount e.queue+1))
        (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))) =
    atR 0 (h-1-xcount e.queue) [] (G::positiveTape z e) at v
  rw [off_len,blankPad6] at v
  refine ⟨v,?_⟩
  intro i hi
  have within : i < (off (positiveTicks z c e)).length := by simpa using hi
  have ob := (Path6.exec p).2 i within
  change (target.step (target.advance i
      (atR 0 h (run G (xcount e.queue+1))
        (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))))).2 =
    .executed (off (positiveTicks z c e))[i] false at ob
  rw [blankPad6,off_get _ _ within] at ob
  exact congrArg Tick.beep ob

/-- The previously isolated final obligation is now discharged using
the exact original source's own canonical positive word. -/
theorem positive_cuts : PositiveCuts := by
  intro h w z c ds src
  obtain ⟨e,ee⟩ := exit_some c 0 [] ds
  obtain ⟨B,older,V,pp,vv,vn,m,eq⟩ := positive_canonical z c ds e ee
  have entering : encoding6 h w =
      atR 0 h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0])) := by
    rw [split_pos w z c ds src]
    simp only [encoding6,List.append_assoc,List.cons_append,blocks_zero_pad,blocks]
  have drop : (older++[0]).dropLast = older := by simp
  simp only [Agreement,action,src,ee,pp,Option.getD_some,drop,← vv]
  have out := positive_literal6 h z c ds e ee
  change target.advance (positiveTicks z c e)
      (atR 0 h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))) =
    atR 0 (h-1-xcount e.queue) [] (G::positiveTape z e) ∧ _
    at out
  constructor
  · rw [entering,out.1,eq,m]
    simp only [encoding6]
    have hh : h-1-(B.sum:Int)=h+(-1-B.sum) := by omega
    rw [hh]
  · intro i hi
    rw [entering,out.2 i hi]
    simp

/-- Whole cold marked-process equality, at the same pre-transition
index for every natural tick. No finite replay is a proof input. -/
theorem exact_events (t : Nat) :
    target.eventSystem.BeepAt t ↔ machine.eventSystem.BeepAt t :=
  exact_events_of_positive positive_cuts t


end Stair28.TwoProtectorPositive
