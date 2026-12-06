import Stair28.Flight

namespace Stair28
open TMLib.Generic

@[simp] theorem data_nil : Data [] := by intro x hx; simp at hx
theorem data_cons {x : Ink} {xs : List Ink} : Data (x::xs) ↔ (x = X ∨ x = P) ∧ Data xs := by
  constructor
  · intro h
    exact ⟨h _ (by simp), fun y hy => h _ (List.mem_cons_of_mem _ hy)⟩
  · rintro ⟨hx,h⟩ y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact h _ hy

theorem data_append {xs ys : List Ink} : Data (xs++ys) ↔ Data xs ∧ Data ys := by
  constructor
  · intro h
    exact ⟨fun x hx => h _ (List.mem_append_left _ hx), fun x hx => h _ (List.mem_append_right _ hx)⟩
  · rintro ⟨hx,hy⟩ x h
    exact (List.mem_append.mp h).elim (hx _) (hy _)

theorem data_zeros (n : Nat) : Data (run P n) := fun _ h => Or.inr (run_mem h)

def rotate (q : List Ink) : List Ink :=
  match q with
  | [] => []
  | x::xs => xs ++ [x]

@[simp] theorem rotate_len (q : List Ink) : (rotate q).length = q.length := by
  cases q <;> simp [rotate]

theorem rotate_data (q : List Ink) (d : Data q) : Data (rotate q) := by
  cases q with
  | nil => exact data_nil
  | cons x xs =>
    obtain ⟨hx,hd⟩ := data_cons.mp d
    exact data_append.mpr ⟨hd,data_cons.mpr ⟨hx,data_nil⟩⟩

def xcount : List Ink → Nat
  | [] => 0
  | x::xs => (if x = X then 1 else 0) + xcount xs

@[simp] theorem xcount_nil : xcount [] = 0 := rfl
@[simp] theorem xcount_X (xs : List Ink) : xcount (X::xs) = xcount xs+1 := by
  simp [xcount, Nat.add_comm]
@[simp] theorem xcount_P (xs : List Ink) : xcount (P::xs) = xcount xs := by
  simp [xcount, show P ≠ X by decide]

theorem xcount_append (xs ys : List Ink) : xcount (xs++ys) = xcount xs+xcount ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [xcount,ih,Nat.add_assoc]

@[simp] theorem rotate_xcount (q : List Ink) : xcount (rotate q) = xcount q := by
  cases q with
  | nil => rfl
  | cons x xs => simp [rotate,xcount_append,xcount,Nat.add_comm]

/-- Produce k real glyphs into the right tape and return the residual queue.
The output stores those glyphs in physical nearest-first order. -/
def paid : Nat → List Ink → List Ink × List Ink
  | 0,q => (q,[])
  | _+1,[] => ([],[])
  | n+1,x::xs =>
    let out := paid n (xs++[x])
    (out.1,out.2++[x])

@[simp] theorem paid_len (n : Nat) (q : List Ink) : (paid n q).1.length = q.length := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => cases q <;> simp [paid,ih]

@[simp] theorem paid_count (n : Nat) (q : List Ink) : xcount (paid n q).1 = xcount q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => cases q <;> simp [paid,ih,xcount_append,xcount,Nat.add_comm]

theorem paid_data (n : Nat) (q : List Ink) (d : Data q) : Data (paid n q).1 := by
  induction n generalizing q with
  | zero => exact d
  | succ n ih =>
    cases q with
    | nil => exact data_nil
    | cons x xs => exact ih _ (rotate_data (x::xs) d)

/-- A finite positive bank rotates a fixed nonempty queue exactly once per
genuine B. No clock step assumes an unpaid coupon or a data-address oracle. -/
theorem paid_path (h : Int) (n : Nat) (q r pad : List Ink)
    (d : Data q) (nonempty : q ≠ []) :
    Path (LAt FETCH h (q ++ run B n ++ pad) r) (off (n*(2*q.length+1)))
      (LAt FETCH (h-n) ((paid n q).1 ++ pad) ((paid n q).2 ++ r)) := by
  induction n generalizing h q r with
  | zero => simpa [paid] using Path.done (LAt FETCH h (q++pad) r)
  | succ n ih =>
    cases q with
    | nil => exact False.elim (nonempty rfl)
    | cons x xs =>
      obtain ⟨hx,hd⟩ := data_cons.mp d
      have p := funded h xs (run B n ++ pad) r x hx hd
      have dn : Data (xs++[x]) := rotate_data (x::xs) d
      have nn : xs++[x] ≠ [] := by simp
      have pn := ih (h-1) (xs++[x]) (x::r) dn nn
      have pn' :
          Path (LAt FETCH (h-1) (xs++x::(run B n ++ pad)) (x::r))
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


def zeroTailCost : Nat → Nat
  | 0 => 0
  | n+1 => (2*n+3) + zeroTailCost n

theorem consume_zeros (h : Int) (n k : Nat) (r : List Ink) :
    Path (LAt FETCH h (run P n ++ run G (k+1)) r) (off (zeroTailCost n))
      (LAt FETCH (h-n) (run G (k+1)) (run P n ++ r)) := by
  induction n generalizing h r with
  | zero => simpa [zeroTailCost] using Path.done (LAt FETCH h (run G (k+1)) r)
  | succ n ih =>
    have p := unfunded h (run P n) (run G k) r P (Or.inr rfl) (data_zeros n)
    have next := ih (h-1) (P::r)
    have hh : h-1-(n:Int)=h-(n+1) := by omega
    rw [hh] at next
    have next' : Path (LAt FETCH (h-1) (run P n ++ EmptyPay P::run G k) (P::r))
        (off (zeroTailCost n)) (LAt FETCH (h-(n+1)) (run G (k+1)) (run P n ++ P::r)) :=
      next
    have all := p.append next'
    have hr : run P n ++ P::r = run P (n+1) ++ r := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun w => w++r) (run_snoc P n)
    have hc : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    simpa only [lat_cons,run_len,off_sum,zeroTailCost,hr,hc,run_succ,List.cons_append] using all

def unpaidCost : List Ink → Nat → Nat
  | [], m => zeroTailCost m
  | x::xs,m => (2*(xs.length+m)+3) + unpaidCost xs (m + if x=X then 1 else 0)

/-- After the real bank is empty, each original X can emit exactly one P.
A queued P emits nothing, including every new P emitted in this pass. The
left G suffix denotes the genuine blank exterior; it is representational,
the native transitions still explicitly test the nearest G. -/
theorem unpaid_path (h : Int) (q r : List Ink) (m k : Nat) (d : Data q) :
    Path (LAt FETCH h (q ++ run P m ++ run G (xcount q+k+1)) r)
      (off (unpaidCost q m))
      (LAt FETCH (h-q.length-((m+xcount q:Nat):Int)) (run G (k+1))
        (run P (m+xcount q) ++ q.reverse ++ r)) := by
  induction q generalizing h r m with
  | nil => simpa [unpaidCost] using consume_zeros h m k r
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := data_cons.mp d
    rcases hx with rfl|rfl
    · have ib : xcount xs+1+k = (xcount xs+k)+1 := by omega
      have p := unfunded h (xs++run P m) (run G (xcount xs+1+k)) r X (Or.inl rfl)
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
        Path (LAt FETCH (h-1) (xs ++ run P m ++ EmptyPay X::run G (xcount xs+1+k)) (X::r))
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
    · have p := unfunded h (xs++run P m) (run G (xcount xs+k)) r P (Or.inr rfl)
        (data_append.mpr ⟨hd,data_zeros m⟩)
      have next := ih (h-1) (P::r) m hd
      have tail :
        Path (LAt FETCH (h-1) (xs ++ run P m ++ EmptyPay P::run G (xcount xs+k)) (P::r))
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

end Stair28
