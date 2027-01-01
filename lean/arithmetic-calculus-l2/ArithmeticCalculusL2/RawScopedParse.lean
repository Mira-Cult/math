import ArithmeticCalculusL2.RawScopedRead

/-! Search terms · accept every two-sort operator | exact arity of a marked ATR instance | reify raw de Bruijn formula -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

def parse : {n r : Nat} → (a : Fm) → a.wf [n,r] = true → {b : F n r // b.raw = a}
  | _,_,.bot,_ => ⟨.bot,rfl⟩
  | _,_,.eq d x y,h => readEq d x y h
  | _,_,.mem d x y,h => readMem d x y h
  | n,r,.neg a,h =>
    let q := parse (n:=n) (r:=r) a h
    ⟨.neg q.val,congrArg Fm.neg q.property⟩
  | n,r,.imp a b,h =>
    have v := (Bool.and_eq_true_iff.mp (by rw [Fm.wf] at h; exact h))
    let p := parse (n:=n) (r:=r) a v.1
    let q := parse (n:=n) (r:=r) b v.2
    ⟨.imp p.val q.val,together Fm.imp p.property q.property⟩
  | n,r,.and a b,h =>
    have v := (Bool.and_eq_true_iff.mp (by rw [Fm.wf] at h; exact h))
    let p := parse (n:=n) (r:=r) a v.1
    let q := parse (n:=n) (r:=r) b v.2
    ⟨.and p.val q.val,together Fm.and p.property q.property⟩
  | n,r,.or a b,h =>
    have v := (Bool.and_eq_true_iff.mp (by rw [Fm.wf] at h; exact h))
    let p := parse (n:=n) (r:=r) a v.1
    let q := parse (n:=n) (r:=r) b v.2
    ⟨.or p.val q.val,together Fm.or p.property q.property⟩
  | n,r,.all .nat a,h =>
    let q := parse (n:=n+1) (r:=r) a h
    ⟨.allN q.val,congrArg (Fm.all .nat) q.property⟩
  | n,r,.all (.set .nat) a,h =>
    let q := parse (n:=n) (r:=r+1) a h
    ⟨.allR q.val,congrArg (Fm.all .real) q.property⟩
  | n,r,.all (.set (.set d)) a,h =>
    (noMore (n:=n) (r:=r) d (by rw [Fm.wf,Bool.and_eq_true] at h; exact h.1)).elim
  | n,r,.ex .nat a,h =>
    let q := parse (n:=n+1) (r:=r) a h
    ⟨.exN q.val,congrArg (Fm.ex .nat) q.property⟩
  | n,r,.ex (.set .nat) a,h =>
    let q := parse (n:=n) (r:=r+1) a h
    ⟨.exR q.val,congrArg (Fm.ex .real) q.property⟩
  | n,r,.ex (.set (.set d)) a,h =>
    (noMore (n:=n) (r:=r) d (by rw [Fm.wf,Bool.and_eq_true] at h; exact h.1)).elim

theorem roundTrip (a : Fm) (h : a.wf [n,r] = true) : (parse a h).val.raw = a :=
  (parse a h).property


end ArithmeticCalculusL2.Scoped
