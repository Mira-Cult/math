import Z2DirectStockCold
namespace Z2DirectStockHot
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold

def mark (hot : Bool) (a : Nat) := if hot then due a else a
def prep (hot : Bool) (t : Int→Nat) (a b : Int) : Int→Nat :=
  if hot then strip t a b due else t

@[simp] theorem off (t : Int→Nat) (a b : Int) : prep false t a b=t := rfl

@[simp] theorem empty (hot : Bool) (t : Int→Nat) (a : Int) : prep hot t a a=t := by
  cases hot
  · rfl
  · funext x; unfold prep; simp only [if_true,strip]; split <;> omega

theorem here (hot : Bool) {t : Int→Nat} {a b : Int} {x : Nat}
    (lt:a<b) (read:t a=x) : prep hot t a b a=mark hot x := by
  cases hot <;> simp [prep,strip,lt,read,mark]

theorem write (hot : Bool) (t : Int→Nat) (a b : Int) (x : Nat) :
    patch (prep hot t a b) a x=prep hot (patch t a x) (a+1) b := by
  cases hot
  · rfl
  · funext y; simp only [prep,strip,patch,if_true]; split_ifs <;> omega

def clean (x : Nat) := if x=12 then 1 else x

end Z2DirectStockHot
