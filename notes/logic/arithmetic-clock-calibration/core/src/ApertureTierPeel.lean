import ApertureTierSpectrum
import ApertureOrder

/-! Cut away one actual numerical prefix without inspecting a proof of
normalization. The ordinary selector is pure and never asks a question
to determine whether this is the first call. -/
namespace Aperture.Tier.Prune.Peel
open Aperture.Pure (T Sees Head church power ren sub plug subPower extend liftRen shift dropShift)
open Scan (instArr instAll plugAt)
open Alias (applyInst)
open Native (Paid)

def B := Ty.arr .ground (.arr .ground .ground)
def O := Ty.arr B .ground

def mapTy : Ty → Ty
  | .ground => O
  | .var i => .var i
  | .arr a b => .arr (mapTy a) (mapTy b)
  | .all j a => .all j (mapTy a)
  | .app k f u => .app k f (mapTy u)

theorem mapRename (r : Rename) (u : Ty) :
    mapTy (rename r u) = rename r (mapTy u) := by
  induction u generalizing r <;> simp only [mapTy,rename, *] <;> rfl

theorem mapOperand (j k : Nat) (a : Ty) :
    mapTy (operand j k a) = operand j k (mapTy a) :=
  mapRename _ _

theorem mapArg (j k : Nat) (a : Ty) :
    mapTy (argOperand j a k) = argOperand j (mapTy a) k := by
  cases k
  · rfl
  · exact mapOperand _ _ _

theorem sameGrade (j : Nat)
    (lo : ∀ a v, mapTy (plugAt j a v) = plugAt j (mapTy a) (mapTy v))
    (c : Nat) (a u : Ty) :
    mapTy (inst j c a u) = inst j c (mapTy a) (mapTy u) := by
  induction u generalizing a c with
  | ground => cases j <;> rfl
  | var i =>
    cases j
    · by_cases e : c = i <;> simp [inst,splice,mapTy,e]
    · rfl
  | arr u v l r => simp only [instArr,mapTy,l,r]
  | all k u i => simp only [instAll,mapTy,i,mapOperand]
  | app k f u i =>
    rw [applyInst,mapTy,applyInst]
    dsimp only
    split <;> simp only [lo,mapTy,i,mapArg]

theorem mapInst (j c : Nat) (a u : Ty) :
    mapTy (inst j c a u) = inst j c (mapTy a) (mapTy u) := by
  induction j generalizing c a u with
  | zero => exact sameGrade 0 (fun _ _ => rfl) c a u
  | succ j i => exact sameGrade (j+1) (fun b v => i 0 v b) c a u

def first := T.lam (.lam (.var 1))
def rest := T.lam (.lam (.var 0))

/-- λh b. b (h cᵢ rest) (q (λx. h x rest)). -/
def choose (i : Nat) := T.lam (.lam (.app
  (.app (.var 0) (.app (.app (.var 1) (church i)) rest))
  (.q (.lam (.app (.app (.var 2) (.var 0)) rest)))))

def map (i : Nat) : T → T
  | .var n => .var n
  | .lam b => .lam (map i b)
  | .app f x => .app (map i f) (map i x)
  | .z => .lam .z
  | .q k => .app (choose i) (map i k)

variable {g i : Nat} {Γ : List Ty} {a : Ty} {m : T}

def count (Γ : List Ty) : (n : Nat) →
    Paid g (.var 0 :: .arr (.var 0) (.var 0) :: Γ)
      (power (.var 1) (.var 0) n) (.var 0)
  | 0 => .var rfl
  | n+1 => .app (.var rfl) (count Γ n)

def num (Γ : List Ty) (n : Nat) : Paid g Γ (church n) N :=
  .gen (.lam (.lam (count _ _)))

def left (Γ : List Ty) : Paid g Γ first B :=
  .lam (.lam (.var rfl))

def right (Γ : List Ty) : Paid g Γ rest B :=
  .lam (.lam (.var rfl))

def selector (Γ : List Ty) (i : Nat) :
    Paid g Γ (choose i) (.arr (.arr N O) O) :=
  .lam (.lam (.app (a := .ground) (.app (a := .ground) (.var rfl)
    (.app (a := B) (.app (.var rfl) (num _ i)) (right _)))
      (.q (.lam (.app (a := B) (.app (a := N) (.var rfl) (.var rfl)) (right _))))))

def typed {Γ m a} (i : Nat) (p : Deriv Γ m a) (h : Factor.used p ≤ g) :
    Paid g (Γ.map mapTy) (map i m) (mapTy a) :=
  match p with
  | .var e => .var (by rw [List.getElem?_map,e]; rfl)
  | .lam d => .lam (typed i d h)
  | .app d e => .app (typed i d (Nat.max_le.mp h).1) (typed i e (Nat.max_le.mp h).2)
  | .z => .lam .z
  | .q d => .app (selector _ i) (typed i d h)
  | .gen d => .gen (by
    simpa only [List.map_map,Function.comp_def,mapRename] using typed i d h)
  | .spec x d => by
    rw [mapInst]
    exact .spec _ (Nat.max_le.mp h).1 (typed i d (Nat.max_le.mp h).2)

def child {m} (i : Nat) (p : Seed g m) : Seed g (.app (map i m) first) :=
  let d := Paid.app (typed i p.forget.erase p.forget.grade) (left [])
  seed d.proof d.grade

theorem renamePower (r f x n) :
    ren r (power f x n) = power (ren r f) (ren r x) n := by
  induction n <;> simp only [power,ren, *]

theorem renChurch (r n) : ren r (church n) = church n := by
  simp only [church,ren,renamePower]
  rfl

theorem subChurch (ρ n) : sub ρ (church n) = church n := by
  simp only [church,sub,subPower]
  rfl

theorem mapPower (i f x n) :
    map i (power f x n) = power (map i f) (map i x) n := by
  induction n <;> simp only [power,map, *]

theorem mapChurch (i n) : map i (church n) = church n := by
  simp only [church,map,mapPower]

theorem renChoose (r i) : ren r (choose i) = choose i := by
  simp only [choose,ren,renChurch]
  rfl

theorem subChoose (ρ i) : sub ρ (choose i) = choose i := by
  simp only [choose,sub,subChurch]
  rfl

theorem mapRen (i : Nat) (r : Nat → Nat) (m : T) :
    map i (ren r m) = ren r (map i m) := by
  induction m generalizing r <;> simp only [map,ren,renChoose, *]

theorem mapSub (i : Nat) (ρ : Pure.Env) (m : T) :
    map i (sub ρ m) = sub (map i ∘ ρ) (map i m) := by
  induction m generalizing ρ with
  | lam b h =>
    have e : map i ∘ Pure.up ρ = Pure.up (map i ∘ ρ) := by
      funext x
      cases x
      · rfl
      · exact mapRen _ _ _
    rw [map,sub,sub,map,h,e]
  | _ => simp only [sub,map,subChoose,Function.comp_apply, *]

theorem mapPlug (i : Nat) (b a : T) : map i (plug b a) = plug (map i b) (map i a) := by
  have e : map i ∘ extend a T.var = extend (map i a) T.var := by
    funext x; cases x <;> rfl
  rw [plug,plug,mapSub,e]

theorem mapHead (i : Nat) {m m'} (p : Head m m') : Head (map i m) (map i m') := by
  induction p with
  | beta => rw [mapPlug]; exact .beta
  | left _ h => exact .left h

variable {t : Tree Nat}

theorem takeLeft {x y : T} (p : Sees x t) : Sees (.app (.app first x) y) t := by
  apply Sees.beta (.left .beta)
  apply Sees.beta .beta
  change Sees (plug (shift x) y) t
  rw [dropShift]
  exact p

theorem takeRight {x y : T} (p : Sees y t) : Sees (.app (.app rest x) y) t :=
  .beta (.left .beta) (.beta .beta p)

def selected (i : Nat) (k : T) := T.app (.app k (church i)) rest
def prompt (k : T) := T.q (.lam (.app (.app (shift k) (.var 0)) rest))

theorem chooseStep (i : Nat) (k b : T)
    (p : Sees (.app (.app b (selected i k)) (prompt k)) t) :
    Sees (.app (.app (choose i) k) b) t := by
  apply Sees.beta (.left .beta)
  unfold plug
  simp only [sub,subChurch]
  apply Sees.beta .beta
  change Sees (plug (.app
    (.app (.var 0) (.app (.app (shift k) (church i)) rest))
    (.q (.lam (.app (.app (shift (shift k)) (.var 0)) rest)))) b) t
  have e : sub (extend b T.var) (shift k) = k := dropShift _ _
  simp only [plug,sub,subChurch,Pure.subShift,e]
  exact p

theorem probe {k : T} {f : Nat → Tree Nat} (p : ∀ i, Sees (selected i k) (f i)) :
    Sees (prompt k) (.node f) := by
  apply Sees.ask
  intro n
  apply Sees.beta .beta
  have e : sub (extend (church n) T.var) (shift k) = k := dropShift _ _
  simp only [plug,sub,e]
  exact p _

theorem control (i : Nat) (p : Sees m t) :
    Sees (.app (map i m) rest) t ∧ Sees (.app (map i m) first) (Aperture.root t i) := by
  induction p with
  | stop => exact ⟨.beta .beta .stop,.beta .beta .stop⟩
  | beta step _ h =>
    have a := mapHead i step
    exact ⟨.beta (.left a) h.1,.beta (.left a) h.2⟩
  | @ask k f _ h =>
    have tail (n) : Sees (selected n (map i k)) (f n) := by
      have p := (h n).1
      rw [map,mapChurch] at p
      exact p
    exact ⟨chooseStep _ _ _ (takeRight (probe tail)),chooseStep _ _ _ (takeLeft (tail i))⟩

end Aperture.Tier.Prune.Peel

namespace Aperture.Tier.Prune
open Tree

variable {g : Nat} {u t : Tree Nat}

theorem Spectrum.atIndex (p : Spectrum g t) (i : Nat) : Spectrum g (Aperture.root t i) := by
  obtain ⟨m,⟨d⟩,exactTree⟩ := p
  have seen := (Peel.control i ((exactTree t).mpr rfl)).2
  exact ⟨_,⟨Peel.child i d⟩,fun s => ⟨fun e => e.unique seen,fun h => h.symm ▸ seen⟩⟩

theorem Spectrum.down (p : Spectrum g t) (le : u ≼ t) :
    ∃ v, Spectrum g v ∧ Same u v := by
  induction t with
  | leaf => exact ⟨_,p,le,True.intro⟩
  | node f ih =>
    by_cases h : Tree.node f ≼ u
    · exact ⟨_,p,le,h⟩
    · obtain ⟨i,e⟩ := (Tree.predecessor (f := f) (t := u)).mp h
      exact ih i (p.atIndex i) e

end Aperture.Tier.Prune
