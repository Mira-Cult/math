import GradedClocks.Internal.ApertureTierMeter
import GradedClocks.Internal.ApertureTierOracle

/-! Exact compositional meter on retained CBV values. -/
namespace Aperture.Tier.Native.Meter
open Aperture.Pure (S)
open Scan (ht)
variable {Γ Δ : List Ty} {m n : S} {a b : Ty} {g j : Nat}

def keep (c : Bool) (d : CBV g Γ m a) := scan c d id
def weight (a : Ty) := ht (V a)
def fee (c : Bool) (n : Nat) := if c then 0 else n
def wrk (c : Bool) (a : Ty) := fee c (weight a)
def extra (c : Bool) (j : Nat) (x a : Ty) :=
  if c then j else Scan.scan j 0 (V x) (V a)

variable (c : Bool)

theorem wkC (b : Ty) :
    ht (C (V b)) = weight b + 2 := by
  simp [weight,C,ht]

theorem wtArr (a b : Ty) :
    weight (.arr a b) = max (weight a + 1) (weight b + 3) := by
  change max (weight a) (ht (C (V b))) + 1 = _
  rw [wkC]; omega

theorem wtAll (j : Nat) (a : Ty) : weight (.all j a) = weight a + 1 := by rfl

theorem slide (d : CBV g Γ m a) (k : Nat) (f : Nat → Nat) :
    scan c d (fun z => max k (f z)) = max k (scan c d f) := by
  induction d generalizing f with
  | var | lam | gen => rfl
  | draw => simp only [scan]; omega
  | spec x jg v ih => simp only [scan]; apply ih
  | @app Γ fn arg u a h t l r =>
    have eq (x y : Nat) : appScore c (V a) x y (fun z => max k (f z)) =
        max k (appScore c (V a) x y f) := by simp only [appScore,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm]
    simp only [scan,eq,r,l]

@[simp] theorem keepVar {i} (e : Γ[i]? = some a) :
    keep c (CBV.var (g := g) e) = wrk c a := rfl

@[simp] theorem keepLam (d : CBV g (a::Γ) m b) :
    keep c (.lam d) = max (wrk c (.arr a b)) (keep c d) := by
  unfold keep; rw [scan]
  have q : (fun y => max (localCost c .ground) (max (localCost c (.arr (V b) .ground)) y)) =
      (fun y => max (localCost c (.arr (V b) .ground)) (id y)) := by
    funext y; cases c <;> simp [localCost,ht]
  rw [q,slide]
  change max (wrk c (.arr a b)) _ = _
  cases c <;> simp only [wrk,fee,localCost,wkC,wtArr,Bool.false_eq_true,ite_false,ite_true,ht,← show weight b = ht (V b) from rfl] <;> omega

@[simp] theorem keepGen (e : Pure.ValueForm m) (d : CBV g (Γ.map (rename (bump j))) m a) :
    keep c (CBV.gen (Γ := Γ) e d) = max (wrk c (.all j a)) (keep c d) := rfl

@[simp] theorem keepSpec (x : Ty) (e : j ≤ g) (d : CBV g Γ m (.all j a)) :
    keep c (.spec x e d) = max (extra c j x a) (keep c d) := by
  unfold keep; rw [scan]; exact slide _ _ _ id

theorem applyTop (x y : Nat) :
    appScore c (V b) x y id = max (fee c (weight b + 2)) (max x y) := by
  cases c <;> simp [appScore,localCost,fee,wkC,ht,weight] <;> omega

theorem combine (f : CBV g Γ m (.arr a b)) (d : CBV g Γ n a) :
    keep c (.app f d) = max (fee c (weight b + 2)) (max (keep c f) (keep c d)) := by
  unfold keep; rw [scan]
  have aux (x : Nat) : scan c d (fun y => appScore c (V b) x y id) =
      max (fee c (weight b + 2)) (max (scan c d id) x) := by
    rw [show (fun y => appScore c (V b) x y id) =
        (fun y => max (max (fee c (weight b + 2)) x) (id y)) from by
          funext y; rw [applyTop]; exact (Nat.max_assoc _ _ _).symm,slide]
    omega
  simp only [aux]
  rw [show (fun x => max (fee c (weight b + 2)) (max (scan c d id) x)) =
      (fun x => max (max (fee c (weight b + 2)) (scan c d id)) (id x)) by
       funext x; exact (Nat.max_assoc _ _ _).symm,slide]
  omega

theorem valueBound {t} (d : Paid g Γ t (V a)) :
    wrk c a ≤ max (localCost c (.arr N .ground)) (id (score c d)) := by
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  cases c
  · exact Scan.resultLe d.proof
  · exact Nat.zero_le _

theorem covers (d : CBV g Γ m a) : wrk c a ≤ keep c d := by
  induction d with
  | var e => rw [keepVar]; exact Nat.le_refl _
  | lam => rw [keepLam]; exact Nat.le_max_left _ _
  | app => rw [combine]; cases c <;> simp [wrk,fee]; omega
  | draw =>
    rw [keep,scan]
    exact valueBound c (a := N) (typedNum (g := g) [])
  | gen => rw [keepGen]; exact Nat.le_max_left _ _
  | @spec Γ m j a x e d ih =>
    rw [keepSpec]
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    cases c
    · change weight (inst _ _ _ _) ≤ Scan.scan _ _ (V x) (V a)
      rw [weight,V,encodeInst]
      exact (Scan.Req.bounds (j := j) (c := 0) (a := V x) (u := V a) (Nat.le_refl _)).2.2
    · exact Nat.zero_le _

@[simp] theorem keepApp (f : CBV g Γ m (.arr a b)) (d : CBV g Γ n a) :
    keep c (.app f d) = max (keep c f) (keep c d) := by
  rw [combine,Nat.max_eq_right]
  refine Nat.le_trans ?_ (Nat.le_trans (covers c f) (Nat.le_max_left _ _))
  cases c <;> simp [wrk,fee,wtArr]; omega

theorem outer (f : CBV g [] m (.arr a b)) (d : CBV g [] n a) :
    finalScore c (.app f d) = max (keep c f) (keep c d) := by
  rw [← keepApp]
  unfold finalScore keep
  rw [scan,scan]
  have point (x y : Nat) :
      appScore c (V b) x y (fun _ => 0) = appScore c (V b) x y id := by
    cases c <;> simp [appScore,localCost,ht] <;> omega
  simp only [point]

end Aperture.Tier.Native.Meter

namespace Aperture.Tier.Native.Meter
open Aperture.Pure (S)
open Scan (ht)
open Ask
variable {Γ Δ : List Ty} {m n : S} {a b : Ty} {g j : Nat}

def pad (a : Ty) := max (weight a) 15
theorem wtN : weight N = 7 := rfl
theorem wtI : weight I = 10 := rfl
theorem wtNext : weight Next = 13 := rfl
theorem wtK (a : Ty) : weight (K a) = pad a + 1 := by
  rw [K,wtArr,wtNext,pad]; omega
theorem wtM (a : Ty) : weight (M a) = pad a + 5 := by
  rw [show M a = Ty.arr N (.arr (K a) I) by rfl,wtArr,wtN,wtArr,wtK,wtI]
  unfold pad; omega
theorem wtW (a b : Ty) : weight (.arr a (M b)) = max (weight a + 1) (pad b + 8) := by
  rw [wtArr,wtM]
theorem wtReturn (a : Ty) : weight (.arr a (M a)) = pad a + 8 := by
  rw [wtW,pad]; omega
theorem wtSeq (a b : Ty) :
    weight (.arr (M a) (.arr (.arr a (M b)) (M b))) =
    max (weight a + 6) (pad b + 12) := by
  rw [wtArr,wtM,wtW,wtW]; unfold pad; omega

variable (c : Bool)
@[simp] theorem keepReturn (d : CBV g Γ m a) :
    keep c (returnTyped d) = max (fee c (pad a + 8)) (keep c d) := by
  unfold returnTyped
  erw [keepApp]
  apply congrArg (fun y => max y (keep c d))
  repeat first | erw [keepApp] | erw [keepLam] | erw [keepVar]
  cases c <;> simp only [wrk,fee,ite_true,Bool.false_eq_true,ite_false]
  · simp only [wtM,wtNext,wtArr,wtN,wtI,pad]
    omega
  · rfl

@[simp] theorem keepSeq (d : CBV g Γ m (M a)) (h : CBV g Γ n (.arr a (M b))) :
    keep c (seqTyped d h) =
      max (fee c (max (weight a + 6) (pad b + 12))) (max (keep c d) (keep c h)) := by
  unfold seqTyped
  erw [keepApp,keepApp]
  rw [Nat.max_assoc]
  apply congrArg (fun y => max y (max (keep c d) (keep c h)))
  repeat first | erw [keepApp] | erw [keepLam] | erw [keepVar]
  cases c <;> simp only [wrk,fee,ite_true,Bool.false_eq_true,ite_false]
  · erw [wtSeq a b]
    apply Nat.max_eq_left
    simp only [wtM,wtK,wtNext,wtI,wtArr,wtN,pad,Nat.max_le]
    repeat' constructor <;> omega
  · rfl
end Aperture.Tier.Native.Meter
