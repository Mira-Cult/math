import GradedClocks.Internal.ApertureTierSourceBudget

/-! Price an arbitrary checked term on its written types. The result
    is exactly the reader/CPS price; neither encoding is constructed.
    No named-argument or directness restriction is imposed here. -/

namespace Aperture.Tier.Native.Ask.Quick
open Aperture.Pure.Oracle (E)
open Scan (cost lowerScan scanAll scanArr scanApp)
variable {g : Nat} {Γ : List Ty} {m : E} {a : Ty}

/-- The constant 15 is the height threshold of the continuation
    wrapper. Application counts the positive head at weight five. -/
def ht : Ty → Nat
  | .ground => 7
  | .var _ => 0
  | .all _ u => ht u + 1
  | .app _ _ u => ht u + 5
  | .arr u v => max (ht u + 1) (max (ht v) 15 + 8)

theorem heightEq (a : Ty) : ht a = height a := by
  induction a with
  | ground | var => rfl
  | all _ _ i | app _ _ _ i => rw [ht,i]; rfl
  | arr u v l r => rw [ht,l,r]; exact (Meter.wtW (write u) (write v)).symm

def price (j c : Nat) (a u : Ty) := max (ht a) (max (ht u) (ht (inst j c a u)))

theorem priceEq (j c : Nat) (a u : Ty) :
    price j c a u = cost j c (enc a) (enc u) := by
  rw [cost,← encInst,price,heightEq,heightEq,heightEq]; rfl

def walk (j : Nat) (down : Ty → Ty → Nat) : Nat → Ty → Ty → Nat
  | c, a, .ground => price j c a .ground
  | c, a, .var i => price j c a (.var i)
  | c, a, .arr u v => max (price j c a (.arr u v))
      (max (walk j down c a u) (walk j down c a v))
  | c, a, .all k u => max (price j c a (.all k u))
      (walk j down (raised j c k) (operand j k a) u)
  | c, a, .app k f u =>
      let z := localCut j c k
      let b := argOperand j a k
      max (price j c a (.app k f u))
        (max (walk j down z b u)
          (if j = k+1 ∧ c = f then down (inst j z b u) a else 0))

def scan : Nat → Nat → Ty → Ty → Nat
  | 0 => walk 0 (fun _ _ => 0)
  | k+1 => walk (k+1) (scan k 0)

theorem walkEq (j : Nat) (down : Ty → Ty → Nat)
    (lo : ∀ x u, down x u = lowerScan j (enc x) (enc u))
    (c : Nat) (x u : Ty) :
    walk j down c x u = Scan.scan j c (enc x) (enc u) := by
  induction u generalizing x c with
  | ground =>
    rw [walk,priceEq,show Scan.scan j c (enc x) (enc .ground) = _
      from Quiet.num.silent j c (enc x)]
    rfl
  | var i =>
    rw [walk,priceEq]; cases j <;> rfl
  | arr _ _ l r => rw [walk,priceEq,scanEncodedArrow,l,r]
  | all k u ih =>
    rw [walk,priceEq,show enc (.all k u) = .all k (enc u) from rfl,scanAll,ih,encOperand]
  | app k f u ih =>
    rw [walk,priceEq,show enc (.app k f u) = .app k f (enc u) from rfl,scanApp]
    simp only [ih,lo,encArg,encInst]

theorem scanEq (j c : Nat) (x u : Ty) :
    scan j c x u = Scan.scan j c (enc x) (enc u) := by
  induction j generalizing c x u with
  | zero => exact walkEq _ _ (fun _ _ => rfl) _ _ _
  | succ j ih => exact walkEq _ _ (fun x u => ih 0 x u) _ _ _

def pad (a : Ty) := max (ht a) 15

def showAt (r : Bool) (a : Ty) (n : Nat) :=
  if r then n else max (pad a + 8) n

def width : {Γ : List Ty} → {m : E} → {a : Ty} → Check g Γ m a → Bool → Nat
  | _, _, a, .ret _, r => showAt r a (ht a)
  | _, _, _, .lam (a := u) (b := a) t, r =>
      showAt r (.arr u a) (max (ht (.arr u a)) (width t false))
  | _, _, _, .zero, r => showAt r .ground 7
  | _, _, _, .succ _, _ => 23
  | _, _, b, .call (a := a) _ _, _ => ht (.arr a b)
  | _, _, b, .bind (a := a) p q, _ =>
      max (max (ht a + 6) (pad b + 12)) (max (width p false) (width q false))
  | _, _, a, .recN _ _ _, _ => pad a + 20
  | _, _, _, .gen (j := j) (a := u) _ t, r =>
      showAt r (.all j u) (max (ht (.all j u)) (width t true))
  | _, _, _, .spec (j := j) (a := u) x _ _ t, r =>
      showAt r (inst j 0 x u) (max (scan j 0 x u) (width t true))

theorem exactWidth (d : Check g Γ m a) (r : Bool) :
    width d r = charge false d r := by
  induction d generalizing r <;>
    simp_all only [width,charge,scanEq,showAt,pad,heightEq]
  all_goals rfl

open Pure.Online (Library Test)
variable {e : Test}

/-- The library cost is retained unchanged. Only the varying checked
    witness part is replaced with a direct scan of its written types. -/
def launch (L : Library e) (w : Source g) :=
  (max (libraryCost true L) (requests w.typed),
   3 * max (libraryCost false L) (width w.typed false) + 6)

theorem launchEq (L : Library e) (w : Source g) : launch L w = Ask.launch L w := by
  rw [launch,Ask.launch,exactWidth,requested]

end Aperture.Tier.Native.Ask.Quick
