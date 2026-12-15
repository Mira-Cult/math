import Stair28.Queue

namespace Stair28
open TMLib.Generic
open Geometry (LR)

theorem run_join (x : Ink) (m n : Nat) : run x m ++ run x n = run x (m+n) := by
  induction m with
  | zero => simp
  | succ m ih => simpa [Nat.succ_add] using congrArg (x :: ·) ih

theorem run_X_snoc (n : Nat) (r : List Ink) : run X n ++ X::r = run X (n+1) ++ r := by
  simpa only [List.append_assoc,List.singleton_append,run_succ] using
    congrArg (fun w => w++r) (run_snoc X n)

theorem data_run_X (n : Nat) : Data (run X n) := fun _ hy => Or.inl (run_mem hy)

theorem data_cons_P {l : List Ink} (d : Data l) : Data (P::l) :=
  data_cons.mpr ⟨Or.inr rfl,d⟩

/-- Initial and promoted searches use the true rightward old-RESTORE
scan across the candidate; the closing stable P is an actual turn, never
a painted transit U. This makes the next test scan right to left. -/
theorem seek_candidate (h : Int) (n : Nat) (l r : List Ink) :
    Path ⟨RESTORE,h,l,run X n ++ P::r⟩ (off (n+1))
      (LAt FETCH (h+n-1) (run X n ++ l) (P::r)) := by
  have s := Path.scanR RESTORE id (run X n) (P::r) l h
    (by intro y hy; rw [run_mem hy]; rfl)
  have arm := Path.one_L (q:=RESTORE) (q':=FETCH) (x:=P) (w:=P) (m:=false)
      (h:=h+n) (l:=run X n++l) (r:=r) rfl
  have st : Path ⟨RESTORE,h,l,run X n ++ P::r⟩ (off n)
      (LAt RESTORE (h+n) (P::run X n++l) r) := by
    simpa only [off,lat_cons,run_len,List.map_id,run_reverse,List.cons_append] using s
  have out := st.append arm
  have hh : off n ++ [false] = off (n+1) := by rw [←off_sum]; rfl
  rw [hh] at out
  exact out

def testedCost (k units : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2*(n+1+units+k)+3) + testedCost (k+1) units n

/-- Batch complete exact tests, rightmost first: every attempted X in
this batch really has an O loan, and the restored X debtor is to the
right of the next candidate cursor. -/
theorem compare_batch (h : Int) (k n lenders units : Nat) (past r : List Ink) :
    Path (LAt FETCH h (run X (n+units) ++ P::run X k ++ run O (n+lenders) ++ past) r)
      (off (testedCost k units n))
      (LAt FETCH (h-n) (run X units ++ P::run X (k+n) ++ run O lenders ++ past) (run X n++r)) := by
  induction n generalizing h k r with
  | zero =>
    simpa [testedCost] using
      Path.done (LAt FETCH h (run X units ++ P::run X k ++ run O lenders ++ past) r)
  | succ n ih =>
    let D := run X (n+units) ++ P::run X k
    have d : Data D := data_append.mpr ⟨data_run_X _,data_cons_P (data_run_X _)⟩
    have p := compare_pay h D (run O (n+lenders)++past) r d
    have next := ih (h-1) (k+1) (X::r)
    have eq1 : D++X::(run O (n+lenders)++past) =
        run X (n+units) ++ P::run X (k+1) ++ run O (n+lenders) ++ past := by
      dsimp [D]
      simp only [List.append_assoc,List.cons_append,run_X_snoc]
    have next' : Path (LAt FETCH (h-1) (D++X::(run O (n+lenders)++past)) (X::r))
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

def Salvage (x : Ink) : Ink := if x=O then X else x

theorem low_fly {x : Ink} (h : x=X ∨ x=P ∨ x=O) :
    trans FU x = a (Paint (Salvage x)) .left FU := by
  rcases h with rfl|rfl|rfl <;> rfl

theorem salvage_data (D : List Ink) (d : ∀ x ∈ D, x=X ∨ x=P ∨ x=O) :
    Data (D.map Salvage) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rcases d x hx with rfl|rfl|rfl <;> decide

/-- Once the actual tested cursor reaches center P, FU settles all remaining
old O, paints the transient corridor, and commits the actual owed E. It
repays to precisely the original held P, not an intermediate old P. -/
theorem low_turn (h : Int) (D bank r : List Ink) (d : ∀ x ∈ D,x=X∨x=P∨x=O) :
    Path ⟨FETCH,h,D++E::bank,P::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D.map Salvage ++ P::bank) (P::r)) := by
  have sw := Path.scanL FU (fun x => Paint (Salvage x)) D (E::bank) (P::r) (h-1)
    (by intro y hy; exact low_fly (d y hy))
  have sw' : Path (LAt FU (h-1) (D++E::bank) (P::r)) (off D.length)
    ⟨FU,h-1-D.length,bank,E::((D.map Salvage).map Paint).reverse ++ P::r⟩ := by
    simpa only [off,lat_cons,List.map_map,Function.comp_def,List.cons_append] using sw
  have tail := finish_flight (h-1-D.length+1) (D.map Salvage) bank r P P (Or.inr rfl) (salvage_data D d)
  simp only [List.length_map] at tail
  have hc : h-1-(D.length:Int)+1+D.length-1=h-1 := by omega
  rw [hc] at tail
  have commit := Path.then_R (q:=FU) (q':=RESTORE) (x:=E) (w:=P) (m:=false) rfl tail
  have done := Path.then_L (q:=FETCH) (q':=FU) (x:=P) (w:=P) (m:=false) rfl (sw'.append commit)
  simpa only [lat_cons,←off_succ,off_sum,show D.length+(D.length+1+1)+1=2*D.length+3 by omega] using done


/-- Reclassify exactly the tested X suffix as the next lender and proceed
to the untouched next candidate through its true separator P. -/
theorem make_lender (h : Int) (c : Nat) (left r : List Ink) :
    Path ⟨STRIP,h,left,run X c++P::r⟩ (off (c+1))
      ⟨RESTORE,h+c+1,P::run O c++left,r⟩ := by
  have s := Path.scanR STRIP (fun _ => O) (run X c) (P::r) left h
    (by intro x hx; rw [run_mem hx]; rfl)
  have s' : Path ⟨STRIP,h,left,run X c++P::r⟩ (off c)
      ⟨STRIP,h+c,run O c++left,P::r⟩ := by
    simpa only [off,run_len,run_map_const,run_reverse] using s
  have right := Path.one_R (q:=STRIP) (q':=RESTORE) (x:=P) (w:=P) (m:=false)
    (h:=h+c) (l:=run O c++left) (r:=r) rfl
  have append : off c ++ [false]=off (c+1) := by rw [←off_sum]; rfl
  simpa only [append,List.cons_append] using s'.append right

/-- A failed extra test can reach E only after every true O lender has
been used. HIGH repays the reversible corridor; the actual G borrower
is the first true G and is restored to X before reclassifying the c
already-tested X's on its right. E is not published in this path. -/
theorem high_turn (h : Int) (c : Nat) (D bank r : List Ink) (d : Data D) :
    Path ⟨FETCH,h,D++E::bank,X::run X c++P::r⟩ (off (2*D.length+c+4))
      ⟨RESTORE,h+c+2,P::run O c++X::D++E::bank,r⟩ := by
  let remain := run X c++P::r
  have s := Path.scanL FX Paint D (E::bank) (G::remain) (h-1)
    (by intro y hy; exact fly_paint (x:=X) (Or.inl rfl) (d y hy))
  have left : Path (LAt FX (h-1) (D++E::bank) (G::remain)) (off D.length)
      ⟨FX,h-1-D.length,bank,E::(D.map Paint).reverse++G::remain⟩ := by
    simpa only [off,lat_cons,List.cons_append] using s
  have restored := restore_corridor HIGH (Or.inr rfl) (h-1-D.length+1) D (E::bank) (G::remain) d
  have ht : h-1-(D.length:Int)+1+D.length=h := by omega
  rw [ht] at restored
  have next := make_lender (h+1) c (X::D++E::bank) r
  have hh : h+1+(c:Int)+1=h+c+2 := by omega
  rw [hh] at next
  have repair := Path.then_R (q:=HIGH) (q':=STRIP) (w:=X) (x:=G) (m:=false) rfl next
  have rise := Path.then_R (q:=FX) (q':=HIGH) (w:=E) (x:=E) (m:=false) rfl
    (restored.append repair)
  have all := Path.then_L (q:=FETCH) (q':=FX) (w:=G) (x:=X) (m:=false) rfl (left.append rise)
  simp only [lat_cons,←off_succ,off_sum,remain,List.cons_append] at all
  have clock : D.length+(D.length+(c+1+1)+1)+1=2*D.length+c+4 := by omega
  rw [clock] at all
  simpa only [List.cons_append,List.append_assoc] using all

/-- Paid entry on the first real positive height. SHELF/X authors E
and explicitly cannot mark. The true sentinel P after each candidate
will later be checked by seek_candidate. -/
theorem strip (h : Int) (z c : Nat) (r pad : List Ink) :
    Path ⟨FETCH,h,pad,G::run P z++run X (c+1)++P::r⟩ (off (z+c+3))
      ⟨RESTORE,h+z+c+3,P::run O c++E::(run B (z+1)++pad),r⟩ := by
  have bank := Path.scanR SHELF (fun _ => B) (run P z) (X::run X c++P::r) (B::pad) (h+1)
    (by intro x hx; rw [run_mem hx]; rfl)
  have hs : run B z ++ B::pad = run B (z+1) ++ pad := by
    simpa only [List.append_assoc,List.singleton_append,run_succ] using
      congrArg (fun l => l++pad) (run_snoc B z)
  have bank' : Path ⟨SHELF,h+1,B::pad,run P z++X::run X c++P::r⟩ (off z)
    ⟨SHELF,h+1+z,run B (z+1)++pad,X::run X c++P::r⟩ := by
    simpa only [off,hs,List.append_assoc,List.cons_append,run_len,run_map_const,run_reverse] using bank
  have rest := make_lender (h+1+z+1) c (E::(run B (z+1)++pad)) r
  have hh : h+1+(z:Int)+1+c+1=h+z+c+3 := by omega
  rw [hh] at rest
  have carve := Path.then_R (q:=SHELF) (q':=STRIP) (w:=E) (x:=X) (m:=false) rfl rest
  have start := Path.then_R (q:=FETCH) (q':=SHELF) (w:=B) (x:=G) (m:=false) rfl (bank'.append carve)
  simpa only [←off_succ,off_sum,show z+(c+1+1)+1=z+c+3 by omega,
    run_succ,List.append_assoc,List.cons_append] using start

end Stair28
