import ApertureTierPrune

/-! Close the potential free type names in the bounded derivation.
Discarded positive variables stand for a constant ground-valued family,
not for a hole to be filled on first use. -/
namespace Aperture.Tier.Prune
open Scan (instArr instAll plugAt)
open Alias (applyInst)
open Aperture.Pure (T)

abbrev Depth := Nat → Nat
def more (d : Depth) (j : Nat) : Depth := fun k => if j = k then d k+1 else d k
def pre (d : Depth) : Nat → Depth
  | 0 => d
  | j+1 => more d j

def trim (d : Depth) : Ty → Ty
  | .ground => .ground
  | .var i => if i < d 0 then .var i else .ground
  | .arr u v => .arr (trim d u) (trim d v)
  | .all j u => .all j (trim (more d j) u)
  | .app k f u => if f < d (k+1) then .app k f (trim (pre d k) u) else .ground

variable {g j k c : Nat} {d e : Depth} {r : Rename}

theorem swap (d : Depth) (j k : Nat) : more (more d j) k = more (more d k) j := by
  funext l
  unfold more
  split <;> split <;> rfl

theorem swapPre (d : Depth) (j k : Nat) : pre (more d j) k = more (pre d k) j := by
  cases k
  · rfl
  · exact swap _ _ _

def Binds (d e : Depth) (r : Rename) := ∀ k i, r k i < e k ↔ i < d k

theorem Binds.lifted (p : Binds d e r) (j : Nat) :
    Binds (more d j) (more e j) (lift r j) := by
  intro k i
  by_cases h : j = k
  · subst k
    cases i <;> simp [lift,up,more,p _ _]
  · simpa only [lift,more,ite_eq_right h] using p k i

theorem Binds.operand (p : Binds d e r) (j : Nat) :
    Binds (pre d j) (pre e j) (under r j) := by
  cases j
  · exact p
  · exact p.lifted _

theorem Binds.bumped (d : Depth) (j : Nat) : Binds d (more d j) (bump j) := by
  intro k i
  by_cases h : j = k <;> simp [bump,more,h]

theorem trimRename (p : Binds d e r) (u : Ty) : trim e (rename r u) = rename r (trim d u) := by
  induction u generalizing d e r with
  | ground => rfl
  | var i =>
    by_cases h : i < d 0 <;> simp only [rename,trim,p _ _,h,ite_true,ite_false]
  | arr _ _ l h => simp only [rename,trim,l p,h p]
  | all k _ i => simp only [rename,trim,i (p.lifted k)]
  | app k f _ i =>
    by_cases h : f < d (k+1) <;>
      simp only [rename,trim,p _ _,h,ite_true,ite_false,i (p.operand k)]

theorem trimOperand (d : Depth) (j k : Nat) (x : Ty) :
    trim (pre (more d k) j) (operand j k x) = operand j k (trim (pre d j) x) :=
  trimRename ((Binds.bumped d k).operand j) x

theorem trimArg (d : Depth) (j k : Nat) (x : Ty) :
    trim (pre (pre d k) j) (argOperand j x k) = argOperand j (trim (pre d j) x) k := by
  cases k
  · rfl
  · exact trimOperand _ _ _ _

theorem next (e : c ≤ d j) (k : Nat) : raised j c k ≤ more d k j := by
  by_cases h : j = k
  · subst k; simpa [raised,more] using e
  · simpa [raised,more,h,Ne.symm h] using e

theorem nextPre (e : c ≤ d j) (k : Nat) : localCut j c k ≤ pre d k j := by
  cases k
  · exact e
  · exact next e _

theorem inherited (e : c ≤ d j) (f k : Nat) (miss : ¬ (j = k ∧ c = f)) :
    (f < more d j k ↔ (if j = k then lower c f else f) < d k) := by
  by_cases h : j = k
  · subst k
    simp only [more,ite_true,lower]
    split
    · next h =>
        cases f with
        | zero => exact False.elim (Nat.not_lt_zero c h)
        | succ f => exact Nat.succ_lt_succ_iff
    · next h =>
        have q := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h)
          (show f ≠ c from fun eq => miss ⟨rfl,eq.symm⟩)
        have a := Nat.lt_of_lt_of_le q e
        exact iff_of_true (Nat.lt_succ_of_lt a) a
  · simp only [more,ite_eq_right h]

theorem single (lowerStep : ∀ (d : Depth) a v,
    trim d (plugAt j a v) = plugAt j (trim (pre d j) a) (trim (pre d (j-1)) v))
    (e : c ≤ d j) (x u : Ty) :
    trim d (inst j c x u) = inst j c (trim (pre d j) x) (trim (more d j) u) := by
  induction u generalizing d c x with
  | ground => cases j <;> rfl
  | var i =>
    cases j with
    | zero =>
      by_cases same : c = i
      · subst i
        have below : c < more d 0 0 := by simpa [more] using Nat.lt_succ_of_le e
        simp [trim,below,inst,splice,pre]
      · have valid : i < more d 0 0 ↔ lower c i < d 0 :=
          inherited e i 0 (fun h => same h.2)
        by_cases keep : lower c i < d 0 <;> simp [trim,inst,splice,valid,keep,same]
    | succ j =>
      by_cases keep : i < d 0 <;> simp [trim,inst,splice,more,keep]
  | arr u v l r => rw [instArr,trim,trim,instArr,l e,r e]
  | all k u h =>
    rw [instAll,trim,trim,instAll,h (next e k),trimOperand,swap d k j]
  | app k f u h =>
    rw [applyInst,trim]
    dsimp only
    by_cases hit : j = k+1 ∧ c = f
    · obtain ⟨rfl,rfl⟩ := hit
      have below : c < more d (k+1) (k+1) := by simpa [more] using Nat.lt_succ_of_le e
      rw [ite_eq_left below,applyInst]
      dsimp only
      rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,lowerStep]
      rw [Nat.succ_sub_one,h (nextPre e k),trimArg,swapPre]
    · have valid := inherited e f (k+1) hit
      rw [ite_eq_right hit,trim]
      by_cases keep : (if j = k+1 then lower c f else f) < d (k+1)
      · rw [ite_eq_left keep,ite_eq_left (valid.mpr keep),applyInst]
        dsimp only
        rw [ite_eq_right hit,h (nextPre e k),trimArg,swapPre]
      · rw [ite_eq_right keep,ite_eq_right (mt valid.mp keep)]
        cases j <;> rfl

theorem trimInst (e : c ≤ d j) (x u : Ty) :
    trim d (inst j c x u) = inst j c (trim (pre d j) x) (trim (more d j) u) := by
  induction j generalizing d c x u with
  | zero => exact single (fun _ _ _ => rfl) e x u
  | succ j i => exact single (fun d a v => i (Nat.zero_le _) v a) e x u

/-- Literal type names in scope: at application of a head of grade k+1,
the body of a positive-grade argument is checked under its own binder. -/
def Local (d : Depth) : Ty → Prop
  | .ground => True
  | .var i => i < d 0
  | .arr u v => Local d u ∧ Local d v
  | .all j u => Local (more d j) u
  | .app k f u => f < d (k+1) ∧ Local (pre d k) u

theorem trimLocal (d : Depth) (a : Ty) : Local d (trim d a) := by
  induction a generalizing d with
  | ground => exact True.intro
  | var i =>
    rw [trim]
    split
    · assumption
    · exact True.intro
  | arr _ _ l r => exact ⟨l _,r _⟩
  | all _ _ h => exact h _
  | app k f u h =>
    rw [trim]
    split
    · exact ⟨by assumption,h _⟩
    · exact True.intro

theorem Local.fixed {a : Ty} (p : Local d a) : trim d a = a := by
  induction a generalizing d with
  | ground => rfl
  | var i => rw [trim,ite_eq_left (show i < d 0 from p)]
  | arr _ _ l r => rw [trim,l p.1,r p.2]
  | all _ _ h => rw [trim,h p]
  | app _ _ _ h => rw [trim,ite_eq_left p.1,h p.2]

theorem Local.closed {a u : Ty} (e : c ≤ d j) (x : Local (pre d j) a) (y : Local (more d j) u) :
    Local d (inst j c a u) := by
  have h := trimLocal d (inst j c a u)
  rw [trimInst e,x.fixed,y.fixed] at h
  exact h

def Well (g : Nat) (d : Depth) (a : Ty) := Low g a ∧ Local d a

theorem trimWell {a : Ty} (d : Depth) (p : Low g a) : Well g d (trim d a) := by
  refine ⟨?_,trimLocal _ _⟩
  induction a generalizing d with
  | ground => exact True.intro
  | var i => rw [trim]; split <;> exact True.intro
  | arr _ _ l r => exact ⟨l _ p.1,r _ p.2⟩
  | all _ _ h => exact ⟨p.1,h _ p.2⟩
  | app k f _ h =>
    rw [trim]
    split
    · exact ⟨p.1,h _ p.2⟩
    · exact True.intro

inductive Closed (g : Nat) : Depth → List Ty → T → Ty → Type where
  | var {d : Depth} {Γ : List Ty} {i a} : Well g d a → Γ[i]? = some a → Closed g d Γ (.var i) a
  | lam {d : Depth} {Γ b a u} : Well g d a → Closed g d (a::Γ) b u → Closed g d Γ (.lam b) (.arr a u)
  | app {d : Depth} {Γ f x a b} : Closed g d Γ f (.arr a b) → Closed g d Γ x a → Closed g d Γ (.app f x) b
  | z {d : Depth} {Γ} : Closed g d Γ .z .ground
  | q {d : Depth} {Γ k} : Closed g d Γ k (.arr N .ground) → Closed g d Γ (.q k) .ground
  | gen {d : Depth} {Γ : List Ty} {j : Nat} {t a} : j ≤ g →
      Closed g (more d j) (Γ.map (rename (bump j))) t a → Closed g d Γ t (.all j a)
  | spec {d : Depth} {Γ t} {j : Nat} {a} (x : Ty) : j ≤ g → Well g (pre d j) x →
      Closed g d Γ t (.all j a) → Closed g d Γ t (inst j 0 x a)

variable {Γ : List Ty} {m : T} {a : Ty}

theorem Closed.result (p : Closed g d Γ m a) : Well g d a := by
  induction p with
  | var l _ => exact l
  | lam p _ h => exact ⟨⟨p.1,h.1⟩,p.2,h.2⟩
  | app _ _ l _ => exact ⟨l.1.2,l.2.2⟩
  | z | q => exact ⟨True.intro,True.intro⟩
  | gen e _ h => exact ⟨⟨e,h.1⟩,h.2⟩
  | spec _ e l _ h => exact ⟨Low.closed e l.1 h.1.2,Local.closed (Nat.zero_le _) l.2 h.2⟩

def Closed.forget {d : Depth} {Γ m a} (p : Closed g d Γ m a) : At g Γ m a :=
  match p with
  | .var l h => .var l.1 h
  | .lam l k => .lam l.1 k.forget
  | .app d e => .app d.forget e.forget
  | .z => .z
  | .q k => .q k.forget
  | .gen e k => .gen e k.forget
  | .spec x e l k => .spec x e l.1 k.forget

theorem trimN (d : Depth) : trim d N = N := by
  simp [N,trim,more]

def sealAt {Γ m a} (d : Depth) (p : At g Γ m a) :
    Closed g d (Γ.map (trim d)) m (trim d a) :=
  match p with
  | .var l h => .var (trimWell _ l) (by rw [List.getElem?_map,h]; rfl)
  | .lam l k => .lam (trimWell _ l) (sealAt d k)
  | .app l r => .app (sealAt d l) (sealAt d r)
  | .z => .z
  | .q k => .q (by
    have h := sealAt d k
    rw [trim,trimN] at h
    exact h)
  | .gen (j := j) e k => .gen e (by
    have h := sealAt (more d j) k
    simpa only [List.map_map,Function.comp_def,trimRename (Binds.bumped d j)] using h)
  | .spec (j := j) x e l k => by
    rw [trimInst (j := j) (Nat.zero_le _)]
    exact .spec _ e (trimWell _ l) (sealAt d k)

abbrev Seed (g : Nat) (m : T) := Closed g (fun _ => 0) [] m .ground

/-- A grade-bounded, closed certificate for exactly the same erased term.
The numerical observations need no simulation or recoding. -/
def seed (p : Deriv [] m .ground) (e : Factor.used p ≤ g) : Seed g m :=
  sealAt (fun _ => 0) (restrict p e)

theorem At.grade (p : At g Γ m a) : Factor.used p.erase ≤ g := by
  induction p with
  | var | z => exact Nat.zero_le _
  | lam _ _ h | gen _ _ h | q _ h => exact h
  | app _ _ l r => exact Nat.max_le.mpr ⟨l,r⟩
  | spec _ e _ _ h => exact Nat.max_le.mpr ⟨e,h⟩

/-- A high binder may coexist with a surviving low variable. The
discarded head has a body binding that same variable's grade. -/
example :
    capTy 1 (.all 2 (.arr (.app 1 7 (.var 1)) (.app 0 4 (.var 0)))) =
      .arr .ground (.app 0 4 (.var 0)) := rfl

/-- At an active grade-two request a lower-grade binder protects
the formal operand head and the enclosing proper variable survives. -/
example :
    trim (fun _ => 0) (.all 0 (.all 2 (.app 1 0 (.arr (.var 0) (.var 1))))) =
      .all 0 (.all 2 (.app 1 0 (.arr (.var 0) (.var 1)))) := rfl

/-- The free positive head itself is replaced, even if its proper argument is live. -/
example : trim (fun _ => 0) (.all 0 (.app 0 0 (.var 0))) = .all 0 .ground := rfl

end Aperture.Tier.Prune
