import GradedClocks.Internal.ApertureTierEvidence
import GradedClocks.Internal.ApertureTierNumeric

/-! Paired reindexing under arbitrary finite alternations. The common
    equality fixes the grade of every genuinely changed column. A head
    and its current input therefore cannot both change at once. -/

namespace Aperture.Tier.Source.Exchange
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm} {i j : Nat} {g : Stream} {R : PRel}
  {v : Assignment} {ρ : Pure.Oracle.Env} {Δ : Frame c}

variable {d : Ctx} {l r : Rename}

def numbers (h : c.allows .nat = true)
    (p : To (c.push .nat) (e.lift .nat 0) a b) :
    To c e (.all .nat a) (.all .nat b) where
  term := fun Δ f x => .lam (.bind (.call (x+1) 0)
    (p.term (ty a +: Δ.pushNum h) (f+2) 0))
  typed := by
    intro Δ f x he hx
    have hh : Δ.types[f]? = some (ty (e.lift .nat 0)) := by rw [Num.tyLift]; exact he
    have z := p.typed (ty a +: Δ.pushNum h) (f+2) 0 hh rfl
    rw [gradePush] at z
    exact .lam (.bind (.call (a := N) hx rfl) z)
  sound := by
    intro Δ f x g R v ρ ok he hx
    refine ⟨_,.lam,?_⟩
    intro i
    obtain ⟨y,hy,cy⟩ := hx i
    have hh : sem g R (e.lift .nat 0) (v.num i) (ρ f) := by
      rw [Num.semLift,Num.skipZero]; exact he
    obtain ⟨z,hz,cz⟩ := p.sound _ (f+2) 0 _ _ (v.num i) _
      (pushReady (pushNumReady h ok i) (ty a) y) hh cy
    exact ⟨z,.beta (.bind (.call hy) hz),cz⟩

def all (s : SortTy) (hs : c.allows s = true)
    (p : Change (c.push s) (e.lift s 0) a b) :
    Change c e (.all s a) (.all s b) := by
  cases s with
  | nat => exact (numbers hs p.1,numbers hs p.2)
  | set t => exact (sets t hs p.1,sets t hs p.2)

def ex (s : SortTy) (hs : c.allows s = true)
    (p : Change (c.push s) (e.lift s 0) a b) :
    Change c e (.ex s a) (.ex s b) :=
  neg (all s hs (neg p))

structure Column (e : Fm) (t : SortTy) (n i j : Nat) : Prop where
  left : i < n
  right : j < n
  use : i ≠ j → e = equation t i j

theorem same {t : SortTy} {n : Nat} (hi : i < n) : Column e t n i i :=
  ⟨hi,hi,fun h => False.elim (h rfl)⟩

structure Link (d c : Ctx) (e : Fm) (l r : Rename) : Prop where
  length : d.length = c.length
  nums : d.depth .nat = c.depth .nat
  col : ∀ t i, i < d.depth (.set t) →
    Column e t (c.depth (.set t)) (l t.level i) (r t.level i)

theorem Link.allow (h : Link d c e l r) (s : SortTy) (hs : d.allows s = true) :
    c.allows s = true := by
  unfold Ctx.allows at hs ⊢
  rw [← h.length]; exact hs

theorem Link.number (h : Link d c e l r) (a : NumTm) : a.wf d = a.wf c := by
  induction a with
  | zero | var => simp only [NumTm.wf,Ctx.allows,h.length,h.nums]
  | succ _ ih => exact ih
  | add _ _ m n | mul _ _ m n => simp only [NumTm.wf,m,n]

theorem Link.under (h : Link d c e l r) (s : SortTy) (hs : d.allows s = true) :
    Link (d.push s) (c.push s) (e.lift s 0) (Over l s) (Over r s) := by
  have hc := h.allow s hs
  refine ⟨by rw [Ctx.push_length,Ctx.push_length,h.length],?_,?_⟩
  · rw [deeper hs,deeper hc,h.nums]
  · intro t i hi
    rw [deeper hs] at hi
    rw [deeper hc]
    by_cases eq : SortTy.set t = s
    · subst s
      simp only [ite_true,Over,lift] at hi ⊢
      cases i with
      | zero => exact same (Nat.succ_pos _)
      | succ i =>
        have b := h.col t i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨Nat.succ_lt_succ b.left,Nat.succ_lt_succ b.right,?_⟩
        intro ne
        rw [b.use (fun q => ne (congrArg Nat.succ q))]
        simp only [Fm.lift,advance,Z3Source.under,ite_true]
        rfl
    · rw [ite_eq_right eq] at hi
      rw [ite_eq_right eq]
      have atOld (x : Rename) : Over x s t.level = x t.level := by
        cases s with
        | nat => rfl
        | set u => exact ite_eq_right (fun p => eq (congrArg SortTy.set
            ((sameLevel _ _).mp p.symm)))
      rw [atOld,atOld]
      have b := h.col t i hi
      refine ⟨b.left,b.right,?_⟩
      intro ne
      rw [b.use ne]
      simp only [Fm.lift,advance,Z3Source.under,eq,ite_false]

def lowAt (col : Column e .nat (c.depth .real) i j) (t : NumTm)
    (ht : t.wf c = true) : Change c e (.memN t i) (.memN t j) := by
  if h : i = j then
    subst j
    exact keep _ _ _
  else
    rw [col.use h]
    exact both (numberPair _ _ _ _ ht) (atNum _ _ _ ht col.left) (atNum _ _ _ ht col.right)

def higherAt (t : SortTy) (allow : c.allows (.set (.set t)) = true) {x y : Nat}
    (p : Column e t (c.depth (.set t)) i j)
    (q : Column e (.set t) (c.depth (.set (.set t))) x y) :
    Change c e (member t i x) (member t j y) := by
  if h : i = j then
    subst j
    if k : x = y then
      subst y
      exact keep _ _ _
    else
      rw [q.use k]
      exact both (headPair t (inner allow) _ _ _ p.left)
        (Stabilize.atMember c t _ _ allow p.left q.left)
        (Stabilize.atMember c t _ _ allow p.left q.right)
  else
    have sameHead : x = y := by
      by_cases k : x = y
      · exact k
      · have contra := (p.use h).symm.trans (q.use k)
        have eq := SortTy.set.inj (Fm.eq.inj contra).1
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self t.level) (congrArg SortTy.level eq))
    subst y
    rw [p.use h]
    exact both (argPair t (inner allow) _ _ _ p.left p.right q.left)
      (Stabilize.atMember c t _ _ allow p.left q.left)
      (Stabilize.atMember c t _ _ allow p.right q.left)

theorem forSet (t : SortTy) (h : c.allows (.set t) = true)
    (hi : i < c.depth (.set t)) (hj : j < c.depth (.set t)) :
    Link (c.push (.set t)) c (equation t i j)
      (Alias.replace t.level 0 i) (Alias.replace t.level 0 j) := by
  refine ⟨c.push_length _,?_,?_⟩
  · rw [deeper h,ite_eq_right (by intro k; cases k)]
  · intro u k hk
    rw [deeper h] at hk
    by_cases eq : t = u
    · subst u
      rw [ite_eq_left rfl] at hk
      cases k with
      | zero =>
        simp only [Alias.replace,ite_true]
        exact ⟨hi,hj,fun _ => rfl⟩
      | succ k =>
        simp only [Alias.replace,ite_true,Nat.zero_ne_add_one,ite_false,Tier.lower,
          Nat.zero_lt_succ,Nat.succ_sub_one]
        exact same (Nat.lt_of_succ_lt_succ hk)
    · rw [ite_eq_right (fun q => eq (SortTy.set.inj q.symm))] at hk
      simp only [Alias.replace,sameLevel,eq,ite_false]
      exact same hk

theorem again (t : SortTy) (h : c.allows (.set t) = true) :
    (c.push (.set t)).allows (.set t) = true := by
  unfold Ctx.allows at *
  rw [Ctx.push_length]; exact h

theorem two (c : Ctx) (t : SortTy) (h : c.allows (.set t) = true) :
    Link (c.push (.set t)) ((c.push (.set t)).push (.set t)) (equation t 1 0)
      (Alias.gap t.level 0) (Alias.gap t.level 1) := by
  refine ⟨(Ctx.push_length _ _).symm,?_,?_⟩
  · rw [deeper (again t h),ite_eq_right (by intro k; cases k)]
  · intro u i hi
    rw [deeper (again t h)]
    by_cases eq : t = u
    · subst u
      rw [ite_eq_left rfl]
      cases i with
      | zero =>
        unfold Alias.gap
        rw [ite_eq_left ⟨rfl,Nat.le_refl _⟩,
          ite_eq_right (fun k => Nat.not_succ_le_zero 0 k.2)]
        exact ⟨Nat.succ_lt_succ hi,Nat.succ_pos _,fun _ => rfl⟩
      | succ i =>
        simp only [Alias.gap,Nat.zero_le,Nat.succ_le_succ_iff,and_self,ite_true]
        exact same (Nat.succ_lt_succ hi)
    · rw [ite_eq_right (fun q => eq (SortTy.set.inj q.symm))]
      simp only [Alias.gap,sameLevel,eq,false_and,ite_false]
      exact same hi

end Aperture.Tier.Source.Exchange
