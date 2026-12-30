import GentzenEagerPairSHead
import GentzenQuietSourceFuel

namespace Aperture.Pure.Oracle.EagerPairIngress.CostWriter
open Aperture.Pure

def sh3 (t : T) := shift (twice t)
def lifted3 (ρ : Pure.Env) : Pure.Env := extend (.var 2) (sh3 ∘ ρ)

def argK (g k p : T) : T :=
  .lam (.lam (.app (.app (.app (twice g) (.var 1)) (twice k)) (.app (twice p) (.var 0))))

def writer : S → Pure.Env → T → T → T → T
  | .var i, ρ,p,k,c => .app (.app k (ρ i)) (.app p c)
  | .lam b, ρ,p,k,c =>
    .app (.app k (.lam (.lam (.lam
      (writer b (lifted3 ρ) (sh3 p) (.var 1) (.app (sh3 p) (.var 0))))))) (.app p c)
  | .app f a, ρ,p,k,c =>
    writer f ρ p (.lam (.lam (writer a (twice ∘ ρ) (twice p)
      (argK (.var 1) (twice k) (twice p)) (.app (twice p) (.var 0))))) (.app p c)
  | .draw, _,_,_,_ => .z -- no QuietValue draw constructor; not a query translation

def pack (b : S) (ρ : Pure.Env) (p : T) : T :=
  .lam (.lam (.lam (writer b (lifted3 ρ) (sh3 p) (.var 1) (.app (sh3 p) (.var 0)))))

def funK (a : S) (ρ : Pure.Env) (p k : T) : T :=
  .lam (.lam (writer a (twice ∘ ρ) (twice p)
    (argK (.var 1) (twice k) (twice p)) (.app (twice p) (.var 0))))

def encode (p : T) : Value → T
  | .free i => .var i
  | .num n => church n
  | .clos b ρ => pack b (fun i => encode p (ρ i)) p
  | .iter n f => partialNum (church n) (encode p f)

theorem subTwice' (σ : Pure.Env) (t : T) :
    sub (up (up σ)) (twice t) = twice (sub σ t) := subTwice σ t

theorem subSh3 (σ : Pure.Env) (t : T) :
    sub (up (up (up σ))) (sh3 t) = sh3 (sub σ t) := by
  rw [sh3,subShift,subTwice']; rfl

theorem subLifted3 (σ ρ : Pure.Env) :
    sub (up (up (up σ))) ∘ lifted3 ρ = lifted3 (sub σ ∘ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact subSh3 σ (ρ i)

theorem subArgK (σ : Pure.Env) (g k p : T) :
    sub σ (argK g k p) = argK (sub σ g) (sub σ k) (sub σ p) := by
  simp only [argK,sub,subTwice']
  rfl

theorem natural (m : S) (σ ρ : Pure.Env) (p k c : T) :
    sub σ (writer m ρ p k c) =
      writer m (sub σ ∘ ρ) (sub σ p) (sub σ k) (sub σ c) := by
  induction m generalizing σ ρ p k c with
  | var => rfl
  | draw => rfl
  | lam b ih =>
    simp only [writer,sub,ih,subLifted3,subSh3]
    rfl
  | app f a ihf iha =>
    have e : sub (up (up σ)) ∘ (twice ∘ ρ) = twice ∘ (sub σ ∘ ρ) :=
      funext fun i => subTwice' σ (ρ i)
    simp only [writer,ihf,sub,iha,e,subTwice',subArgK]
    rfl

def Moves (a b : T) : Prop := ∃ n, HeadSpan a n b

theorem Moves.refl (a : T) : Moves a a := ⟨0,.nil⟩
theorem Moves.trans {a b c : T} (u : Moves a b) (v : Moves b c) : Moves a c := by
  obtain ⟨n,x⟩ := u
  obtain ⟨m,y⟩ := v
  exact ⟨n+m,x.append y⟩
theorem Moves.left {a b : T} (h : Moves a b) (x : T) :
    Moves (.app a x) (.app b x) := by
  obtain ⟨n,q⟩ := h
  refine ⟨n,?_⟩
  induction q with
  | nil => exact .nil
  | cons s _ ih => exact .cons (.left s) ih

theorem twoHeads (b x y : T) :
    Moves (.app (.app (.lam (.lam b)) x) y) (sub (double x y) b) := by
  refine ⟨2,.cons (.left .beta) ?_⟩
  rw [plug,sub]
  refine .cons .beta ?_
  rw [plug,subComp]
  have e : sub (extend y T.var) ∘ up (extend x T.var) = double x y := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact dropShift y (extend x T.var i)
  rw [e]
  exact .nil

def triple (x y v3 : T) : Pure.Env := extend v3 (double x y)

theorem threeHeads (b x y v3 : T) :
    Moves (.app (.app (.app (.lam (.lam (.lam b))) x) y) v3) (sub (triple x y v3) b) := by
  apply (twoHeads (.lam b) x y).left v3 |>.trans
  refine ⟨1,?_⟩
  rw [sub]
  refine .cons .beta ?_
  rw [plug,subComp]
  have e : sub (extend v3 T.var) ∘ up (double x y) = triple x y v3 := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact dropShift v3 (double x y i)
  rw [e]
  exact .nil

theorem unshift3 (x y v3 t : T) :
    sub (triple x y v3) (sh3 t) = t := by
  unfold sh3 triple shift
  rw [subRen]
  exact doubleTwice x y t

theorem unlift3 (x y v3 : T) (ρ : Pure.Env) :
    sub (triple x y v3) ∘ lifted3 ρ = extend x ρ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact unshift3 x y v3 (ρ i)

theorem applyValue (b : S) (ρ : Pure.Env) (p v k c : T) :
    Moves (.app (.app (.app (pack b ρ p) v) k) c)
      (writer b (extend v ρ) p k (.app p c)) := by
  unfold pack
  apply (threeHeads _ v k c).trans
  rw [natural,unlift3,unshift3]
  simp only [sub,unshift3]
  exact Moves.refl _


theorem applyFunK (a : S) (ρ : Pure.Env) (p k g c : T) :
    Moves (.app (.app (funK a ρ p k) g) c)
      (writer a ρ p (argK g k p) (.app p c)) := by
  unfold funK
  apply (twoHeads _ g c).trans
  have e : sub (double g c) ∘ (twice ∘ ρ) = ρ :=
    funext fun i => doubleTwice g c (ρ i)
  rw [natural,e,subArgK,doubleTwice]
  simp only [sub,doubleTwice]
  exact Moves.refl _

theorem applyArgK (g k p v c : T) :
    Moves (.app (.app (argK g k p) v) c) (.app (.app (.app g v) k) (.app p c)) := by
  unfold argK
  apply (twoHeads _ v c).trans
  simp only [sub,doubleTwice]
  exact Moves.refl _

theorem powerAdd (p c : T) (m n : Nat) :
    power p (power p c n) m = power p c (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change T.app p (power p (power p c n) m) = T.app p (power p c (n + m))
    rw [ih]

theorem stepperCount (p c : T) (m n q : Nat) :
    power p (.app p (.app p (power p (.app p (power p (.app p c) m)) n))) q =
      power p c (m+n+q+4) := by
  change power p (power p (power p (power p (power p (power p (power p c 1) m) 1) n) 1) 1) q = _
  simp only [powerAdd]
  congr 1
  omega

/-- The continuation and starting counter remain arbitrary. The
actual chosen closure and all captured values are retained. -/
theorem actualWriter {m ρ v n} (h : QuietValue m ρ v n) :
    ∀ p k c : T, Moves (writer m (encode p ∘ ρ) p k c)
      (.app (.app k (encode p v)) (power p c n)) := by
  induction h with
  | var => intro p k c; exact Moves.refl _
  | lam => intro p k c; exact Moves.refl _
  | @app ρ σ f a m u v b d e _ _ _ hf ha hb =>
    intro p k c
    let F := encode p (.clos m σ)
    let U := encode p u
    let V := encode p v
    let cf := power p (.app p c) b
    let ca := power p (.app p cf) d
    let env := encode p ∘ ρ
    change Moves (writer f env p (funK a env p k) (.app p c)) _
    apply (hf p (funK a env p k) (.app p c)).trans
    apply (applyFunK a env p k F cf).trans
    apply (ha p (argK F k p) (.app p cf)).trans
    apply (applyArgK F k p U ca).trans
    change Moves (.app (.app (.app (pack m (encode p ∘ σ) p) U) k) (.app p ca)) _
    apply (applyValue m (encode p ∘ σ) p U k (.app p ca)).trans
    have ee : extend U (encode p ∘ σ) = encode p ∘ extend u σ :=
      funext fun i => by cases i <;> rfl
    rw [ee]
    have done := hb p k (.app p (.app p ca))
    simpa only [ca,cf,stepperCount] using done

theorem closedCounter {m ρ v n} (h : QuietValue m ρ v n) (p c : T) :
    Moves (writer m (encode p ∘ ρ) p (.lam (.lam (.var 0))) c) (power p c n) :=
  (actualWriter h p _ c).trans (by
    apply (twoHeads (.var 0) (encode p v) (power p c n)).trans
    exact Moves.refl _)

#print axioms actualWriter
#print axioms closedCounter

end Aperture.Pure.Oracle.EagerPairIngress.CostWriter
