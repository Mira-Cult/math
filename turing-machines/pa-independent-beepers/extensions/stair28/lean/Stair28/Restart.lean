import Stair28.Sweeps

namespace Stair28
open TMLib.Generic
open Geometry (LR)

def run (x : Ink) (n : Nat) : List Ink := List.replicate n x
def off (n : Nat) : List Bool := List.replicate n false

@[simp] theorem run_len (x : Ink) (n : Nat) : (run x n).length = n := by simp [run]
@[simp] theorem run_reverse (x : Ink) (n : Nat) : (run x n).reverse = run x n := by simp [run]
@[simp] theorem run_map_const (x y : Ink) (n : Nat) :
    (run x n).map (fun _ => y) = run y n := by simp [run]
@[simp] theorem run_succ (x : Ink) (n : Nat) : run x (n+1) = x :: run x n := by
  simp [run,List.replicate_succ]
@[simp] theorem run_zero (x : Ink) : run x 0 = [] := rfl
theorem run_mem {x y : Ink} {n : Nat} (h : x ∈ run y n) : x = y :=
  List.eq_of_mem_replicate h

@[simp] theorem off_zero : off 0 = [] := rfl
@[simp] theorem off_succ (n : Nat) : off (n+1) = false :: off n := by simp [off,List.replicate_succ]
@[simp] theorem off_len (n : Nat) : (off n).length = n := by simp [off]

theorem off_sum (m n : Nat) : off m ++ off n = off (m+n) := by
  induction m with
  | zero => simp
  | succ m ih => simpa [Nat.succ_add] using congrArg (false :: ·) ih

theorem run_snoc (x : Ink) (n : Nat) : run x n ++ [x] = x :: run x n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.cons_append] using congrArg (x :: ·) ih

/-- One real three-move paid feed returns to the new X that it has just
authored. It must restore the actual borrowed old X before continuing. -/
theorem paid_feed_one (h : Int) (l r : List Ink) :
    Path ⟨FETCH,h,B::l,X::r⟩ (off 3) ⟨FETCH,h-1,l,X::X::r⟩ := by
  have out := Path.one_L (q:=RESTORE) (q':=FETCH) (h:=h-1+1) (x:=G) (w:=X)
      (l:=X::l) (r:=r) (m:=false) rfl
  have hh : h-1+1-1=h-1 := by omega
  rw [hh] at out
  exact Path.then_L rfl (Path.then_R rfl out)

/-- Every remaining genuine coupon is consumed once. Output is a contiguous
X-run; there is no arbitrary host/position initialization. -/
theorem paid_feed (h : Int) (n : Nat) (r : List Ink) :
    Path ⟨FETCH,h,run B n,X::r⟩ (off (3*n)) ⟨FETCH,h-n,[],run X (n+1)++r⟩ := by
  induction n generalizing h r with
  | zero => simpa using Path.done ⟨FETCH,h,[],X::r⟩
  | succ n ih =>
    have step := paid_feed_one h (run B n) r
    have next := ih (h-1) (X::r)
    have hh : h-1-(n:Int)=h-((n+1:Nat):Int) := by omega
    have xx : run X (n+1) ++ X::r=run X (n+1+1)++r := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun xs => xs++r) (run_snoc X (n+1))
    have hc : 3+3*n=3*(n+1) := by omega
    rw [hh,xx] at next
    simpa only [off_sum,hc,run_succ,List.append_assoc,List.cons_append] using step.append next

/-- With no coupon remaining the last X emits exactly one true P. Borrowing
that P cannot renew output; two three-step flights reach the new guard. -/
theorem terminal_feed (h : Int) (r : List Ink) :
    Path ⟨FETCH,h,[],X::r⟩ (off 6) ⟨FETCH,h-2,[],G::P::X::r⟩ := by
  have h1 : h-1+1=h := by omega
  have h2 : h-1-1=h-2 := by omega
  have h3 : h-2+1=h-1 := by omega
  apply Path.then_L (q:=FETCH) (q':=FX) (x:=X) (w:=G) (m:=false) rfl
  change Path ⟨FX,h-1,[],G::G::r⟩ (off 5) _
  apply Path.then_R (q:=FX) (q':=RESTORE) (x:=G) (w:=P) (m:=false) rfl
  rw [h1]
  apply Path.then_L (q:=RESTORE) (q':=FETCH) (x:=G) (w:=X) (m:=false) rfl
  apply Path.then_L (q:=FETCH) (q':=FU) (x:=P) (w:=P) (m:=false) rfl
  change Path ⟨FU,h-1-1,[],G::P::X::r⟩ (off 2) _
  rw [h2]
  apply Path.then_R (q:=FU) (q':=RESTORE) (x:=G) (w:=G) (m:=false) rfl
  rw [h3]
  have last := Path.one_L (q:=RESTORE) (q':=FETCH) (x:=P) (w:=P) (m:=false)
    (h:=h-1) (l:=[G]) (r:=X::r) rfl
  change Path ⟨RESTORE,h-1,[G],P::X::r⟩ [false] ⟨FETCH,h-2,[],G::P::X::r⟩
  simpa only [h2,lat_cons] using last

/-- All-width nonempty zero restart, with z the number of actual zero
digits. The certifying path contains exactly one true tick at z+2 and
genuinely returns to guard h-2 with the reverse encoding of (z+1,0). -/
theorem restart (h : Int) (z : Nat) :
    Path ⟨FETCH,h,[],G::run P (z+1)⟩
      (false :: (off (z+1) ++ [true] ++ off (3*z+9)))
      ⟨FETCH,h-2,[],G::P::run X (z+1)++[P,P]⟩ := by
  let p : Int := h+1+((z+1:Nat):Int)
  have a := Path.scanR SHELF (fun _ => B) (run P (z+1)) [] [B] (h+1)
    (by intro y hy; rw [run_mem hy]; rfl)
  have collect : Path ⟨SHELF,h+1,[B],run P (z+1)⟩ (off (z+1))
    ⟨SHELF,p,B::B::run B z,[]⟩ := by
    have half : Path ⟨SHELF,h+1,[B],run P (z+1)⟩ (off (z+1))
        ⟨SHELF,p,run B (z+1)++[B],[]⟩ := by
      simpa only [p,off,run_len,run_map_const,run_reverse,List.append_nil] using a
    rw [run_snoc,run_succ] at half
    exact half
  have f := paid_feed (p-1-1+1-1) z [P,P]
  have fp : p-1-1+1-1-(z:Int)=h := by dsimp [p]; omega
  rw [fp] at f
  have q := terminal_feed h (run X z++[P,P])
  have rest := f.append (by simpa only [run_succ,List.cons_append] using q)
  have part_1 :
      Path ⟨RESTORE,p-1-1+1,X::run B z,[P,P]⟩ (false::(off (3*z)++off 6))
        ⟨FETCH,h-2,[],G::P::run X (z+1)++[P,P]⟩ := by
    apply Path.then_L (q:=RESTORE) (q':=FETCH) (x:=P) (w:=P) (m:=false) rfl
    simpa only [lat_cons,run_succ,List.cons_append] using rest
  have part_2 := Path.then_R (q:=FX) (q':=RESTORE) (x:=B) (w:=X) (m:=false) rfl part_1
  have t₂ : Path (LAt FX (p-1-1) (B::run B z) [P,P])
      (false::false::(off (3*z)++off 6)) _ := part_2
  have part_3 := Path.then_L (q:=RESTORE) (q':=FX) (x:=B) (w:=P) (m:=false) (h:=p-1)
    (r:=[P]) rfl t₂
  have out :
      Path ⟨SHELF,p,B::B::run B z,[]⟩ (true::off (3*z+9))
        ⟨FETCH,h-2,[],G::P::run X (z+1)++[P,P]⟩ := by
    apply Path.cons (w:=P) (d:=.left) (q:=RESTORE) (by rfl) (Or.inr (Or.inl rfl))
    change Path ⟨RESTORE,p-1,B::run B z,[B,P]⟩ (off (3*z+9)) _
    simpa only [←off_succ,off_sum,show 3*z+6+1+1+1=3*z+9 by omega,lat_cons] using part_3
  exact Path.then_R (q:=FETCH) (q':=SHELF) (x:=G) (w:=B) (m:=false) rfl
    (by simpa only [List.append_assoc,List.singleton_append] using collect.append out)

theorem restart_ticks (z : Nat) :
    (false :: (off (z+1) ++ [true] ++ off (3*z+9))).length=4*z+12 := by
  simp
  omega

end Stair28
