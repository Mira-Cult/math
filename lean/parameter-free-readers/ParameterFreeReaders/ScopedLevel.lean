import ParameterFreeReaders.ChronologicalLevel
import ParameterFreeReaders.NamedTypes
namespace ParameterFreeReaders
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ty
/-- Replace unused free type indices with Nat. A parameter-free universal
already has a closed body, so it is untouched. No term is altered. -/
def closeFree (n : Nat) : Ty→Ty
  | .nat=>.nat
  | .var i=>if i<n then .var i else .nat
  | .arr a b=>.arr (closeFree n a) (closeFree n b)
  | .all b=>.all b

theorem closeFreeLevel (n : Nat) (a : Ty) : (a.closeFree n).level=a.level := by
  induction a with
  | var i=>simp only [closeFree]; split <;> rfl
  | _=>simp_all [closeFree,level]

theorem closeFreePF {n : Nat} {a : Ty} (h : a.parameterFree) : (a.closeFree n).parameterFree := by
  induction a with
  | var i=>simp only [closeFree]; split <;> trivial
  | arr a b ia ib=>exact ⟨ia h.1,ib h.2⟩
  | _=>exact h

theorem closedMono {n k : Nat} {a : Ty} (h : a.closedAt n) (hn : n≤k) : a.closedAt k := by
  induction a generalizing n k with
  | nat=>trivial
  | var i=>exact Nat.lt_of_lt_of_le h hn
  | arr a b ia ib=>exact ⟨ia h.1 hn,ib h.2 hn⟩
  | all b ih=>exact ih h (Nat.succ_le_succ hn)

theorem closeFreeClosed {n : Nat} {a : Ty} (h : a.parameterFree) : (a.closeFree n).closedAt n := by
  induction a with
  | nat=>trivial
  | var i=>simp only [closeFree]; split
           · assumption
           · trivial
  | arr a b ia ib=>exact ⟨ia h.1,ib h.2⟩
  | all b=>
    change b.closedAt (n+1)
    exact closedMono h.1 (Nat.succ_le_succ (Nat.zero_le _))

theorem closeFreeEq {n : Nat} {a : Ty} (h : a.closedAt n) : a.closeFree n=a := by
  induction a with
  | nat | all=>rfl
  | var i=>simp [closeFree,show i<n from h]
  | arr a b ia ib=>simp only [closeFree,ia h.1,ib h.2]

theorem closeFreeRaise {n : Nat} {a : Ty} (hp : a.parameterFree) :
    (a.rename Nat.succ).closeFree (n+1)=(a.closeFree n).rename Nat.succ := by
  induction a with
  | nat=>rfl
  | var i=>
    simp only [rename,closeFree]
    by_cases h : i<n
    · simp [h,Nat.succ_lt_succ h,rename]
    · have hn : ¬i+1<n+1 := fun q=>h (Nat.lt_of_succ_lt_succ q)
      simp [h,hn,rename]
  | arr a b ia ib=>simp only [rename,closeFree,ia hp.1,ib hp.2]
  | all b ih=>
    rw [rename_closed _ (show (Ty.all b).closedAt 0 from hp.1)]
    simp only [closeFree]
    exact (rename_closed _ (show (Ty.all b).closedAt 0 from hp.1) _).symm

theorem closeFreeInst {n : Nat} {b a : Ty} (hc : b.closedAt 1) (hp : b.parameterFree) :
    (b.instantiate a).closeFree n = b.instantiate (a.closeFree n) := by
  induction b with
  | nat=>rfl
  | var i=>
    have h : i=0 := by change i<1 at hc; omega
    subst i; rfl
  | arr b c ib ic=>
    change Ty.arr ((b.instantiate a).closeFree n) ((c.instantiate a).closeFree n) =
      Ty.arr (b.instantiate (a.closeFree n)) (c.instantiate (a.closeFree n))
    rw [ib hc.1 hp.1,ic hc.2 hp.2]
  | all b ih=>
    have h : (Ty.all b).closedAt 0 := hp.1
    unfold instantiate
    rw [subst_closed _ h,subst_closed _ h]
    rfl
theorem renameFree {a : Ty} (hp : a.parameterFree) (r : Nat→Nat) : (a.rename r).parameterFree := by
  induction a with
  | nat | var=>trivial
  | arr a b ia ib=>exact ⟨ia hp.1,ib hp.2⟩
  | all b ih=>
    rw [rename_closed _ (show (Ty.all b).closedAt 0 from hp.1)]
    exact hp
end Ty

def ScopedAtLevel (n m : Nat) (a : Ty) : Prop := AtLevel m a ∧ a.closedAt n

theorem closeAtLevel {n m : Nat} {a : Ty} (h : AtLevel m a) : ScopedAtLevel n m (a.closeFree n) :=
  ⟨⟨Ty.closeFreePF h.1,(Ty.closeFreeLevel n a).symm ▸ h.2⟩,Ty.closeFreeClosed h.1⟩

/-- Every displayed type is scoped at the actual enclosing binder count.
The source language and operational semantics are unchanged. -/
inductive ScopedLevelTyped (m : Nat) : Nat→List Ty→Term→Ty→Prop where
  | var {n Γ i a} : Γ[i]?=some a → ScopedAtLevel n m a → ScopedLevelTyped m n Γ (.var i) a
  | num {n Γ i} : ScopedLevelTyped m n Γ (.num i) .nat
  | lam {n Γ a b t} : ScopedAtLevel n m a → ScopedLevelTyped m n (a::Γ) t b →
      ScopedLevelTyped m n Γ (.lam t) (.arr a b)
  | app {n Γ a b f x} : ScopedLevelTyped m n Γ f (.arr a b) → ScopedLevelTyped m n Γ x a →
      ScopedLevelTyped m n Γ (.app f x) b
  | gen {n Γ a t} : a.closedAt 1 → a.level+1≤m →
      ScopedLevelTyped m (n+1) (Γ.map (Ty.rename Nat.succ)) t a → ScopedLevelTyped m n Γ (.gen t) (.all a)
  | spec {n Γ a b t} : ScopedAtLevel n m a → ScopedAtLevel n m (b.instantiate a) →
      ScopedLevelTyped m n Γ t (.all b) → ScopedLevelTyped m n Γ (.spec t) (b.instantiate a)
  | draw {n Γ} : ScopedLevelTyped m n Γ .draw .nat
  | recur {n Γ a c z s} : ScopedLevelTyped m n Γ c .nat → ScopedLevelTyped m n Γ z a →
      ScopedLevelTyped m n Γ s (.arr .nat (.arr a a)) → ScopedLevelTyped m n Γ (.recur c z s) a
  | prim {n Γ c t u} : ScopedLevelTyped m n Γ t .nat → ScopedLevelTyped m n Γ u .nat →
      ScopedLevelTyped m n Γ (.prim c t u) .nat

theorem ScopedLevelTyped.atLevel {m n : Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : ScopedLevelTyped m n Γ t a) : ScopedAtLevel n m a := by
  induction h with
  | var _ h=>exact h
  | num | draw | prim=>exact ⟨natAtLevel _,True.intro⟩
  | lam h _ ih=>exact ⟨arrowAtLevel h.1 ih.1,⟨h.2,ih.2⟩⟩
  | app _ _ ih _=>exact ⟨⟨ih.1.1.2,Nat.le_trans (Nat.le_max_right _ _) ih.1.2⟩,ih.2.2⟩
  | gen h hl _ ih=>exact ⟨⟨⟨h,ih.1.1⟩,hl⟩,Ty.closedMono (a:=.all _) h (Nat.zero_le _)⟩
  | spec _ h _ _=>exact h
  | recur _ _ _ _ ih _=>exact ih

/-- Closing unused free type indices preserves the exact erased term
and grade. This eliminates an otherwise real discrepancy between the
language's parameter-free type checker and physical slot scopes. -/
theorem LevelTyped.closeScoped {m : Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : LevelTyped m Γ t a) (ctx : ∀ b∈Γ, b.parameterFree) (n : Nat) :
    ScopedLevelTyped m n (Γ.map (Ty.closeFree n)) t (a.closeFree n) := by
  induction h generalizing n with
  | var lookup hp =>
    refine .var ?_ (closeAtLevel hp)
    simp [List.getElem?_map,lookup]
  | num=>exact .num
  | lam ha ht ih =>
    exact .lam (closeAtLevel ha) (ih (by intro b hb; cases List.mem_cons.mp hb with
       | inl he=>exact he.symm ▸ ha.1
       | inr he=>exact ctx b he) n)
  | app hf hx ihf ihx=>exact .app (ihf ctx n) (ihx ctx n)
  | @gen Γ a t hc hl ht ih =>
    have hctx : ∀ b∈Γ.map (Ty.rename Nat.succ), b.parameterFree := by
      intro b hb
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hb
      exact Ty.renameFree (ctx x hx) _
    have he : (Γ.map (Ty.rename Nat.succ)).map (Ty.closeFree (n+1)) =
        (Γ.map (Ty.closeFree n)).map (Ty.rename Nat.succ) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro x hx
      exact Ty.closeFreeRaise (ctx x hx)
    have hb := ih hctx (n+1)
    rw [he,Ty.closeFreeEq (Ty.closedMono hc (Nat.succ_le_succ (Nat.zero_le _)))] at hb
    exact .gen hc hl hb
  | @spec Γ a b t ha hb ht ih =>
    have pf:=ht.atLevel.1
    have he:=Ty.closeFreeInst (n:=n) (a:=a) pf.1 pf.2
    rw [he]
    exact .spec (closeAtLevel ha) (he ▸ closeAtLevel hb) (ih ctx n)
  | draw=>exact .draw
  | recur _ _ _ ihn ihz ihs=>exact .recur (ihn ctx n) (ihz ctx n) (ihs ctx n)
  | prim _ _ ihx ihy=>exact .prim (ihx ctx n) (ihy ctx n)

theorem LevelTyped.closedScoped {m : Nat} {t : Term} (h : LevelTyped m [] t .nat) :
    ScopedLevelTyped m 0 [] t .nat :=
  h.closeScoped (by simp) 0

#print axioms Ty.closeFreeLevel
#print axioms Ty.closeFreeRaise
#print axioms Ty.closeFreeInst
#print axioms LevelTyped.closeScoped
#print axioms LevelTyped.closedScoped
end ParameterFreeReaders
