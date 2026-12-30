import ArithmeticCalculus.Embedding

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourceSubstCounters
open Z3Source

def shiftN (m : Nat) : NumTm → NumTm
  | .var i => .var (i+m)
  | .zero => .zero
  | .succ t => .succ (shiftN m t)
  | .add l r => .add (shiftN m l) (shiftN m r)
  | .mul l r => .mul (shiftN m l) (shiftN m r)

def shiftTm (m : Nat) : Tm → Tm
  | .num n => .num (shiftN m n)
  | .setVar s i => .setVar s (i+m)

theorem shiftNZero (n : NumTm) : shiftN 0 n=n := by induction n <;> simp_all [shiftN]

theorem shiftTmZero (w : Tm) : shiftTm 0 w=w := by cases w <;> simp [shiftTm,shiftNZero]

theorem shiftNStep (m : Nat) (n : NumTm) :
    (shiftN m n).lift 0 = shiftN (m+1) n := by
  induction n <;> simp_all [shiftN,NumTm.lift,Nat.add_assoc]

theorem shiftTmSort (m : Nat) (w : Tm) : (shiftTm m w).ty=w.ty := by cases w <;> rfl

def bump (target bound : SortTy) (k : Nat) : Nat := if target=bound then k+1 else k

theorem shiftUnder (bound : SortTy) (m : Nat) (w : Tm) :
    (shiftTm m w).lift bound 0 = shiftTm (bump w.ty bound m) w := by
  cases w with
  | num n =>
    cases bound <;> simp [shiftTm,Tm.lift,Tm.ty,bump,shiftNStep]
  | setVar s i =>
    by_cases e : bound = .set s
    · subst bound
      simp [shiftTm,Tm.lift,Tm.ty,bump,Nat.add_assoc]
    · have u : (.set s : SortTy) ≠ bound := fun h => e h.symm
      simp [shiftTm,Tm.lift,Tm.ty,bump,e,u]

/-- Source substitution on the fixed original syntax tree. k is the
depth of the discharged source sort; m is the number of weakening
layers at the original witness's own sort. Neither is a source ID. -/
def subst (s : SortTy) (w : Tm) (k m : Nat) : Fm → Fm
  | .bot => .bot
  | .eq t a b => .eq t (Tm.subst s k (shiftTm m w) a) (Tm.subst s k (shiftTm m w) b)
  | .mem t a b => .mem t (Tm.subst s k (shiftTm m w) a) (Tm.subst s k (shiftTm m w) b)
  | .neg a => .neg (subst s w k m a)
  | .imp a b => .imp (subst s w k m a) (subst s w k m b)
  | .and a b => .and (subst s w k m a) (subst s w k m b)
  | .or a b => .or (subst s w k m a) (subst s w k m b)
  | .all t a => .all t (subst s w (bump s t k) (bump w.ty t m) a)
  | .ex t a => .ex t (subst s w (bump s t k) (bump w.ty t m) a)

theorem substExact (s : SortTy) (w : Tm) (a : Fm) (k m : Nat) :
    subst s w k m a = a.subst s k (shiftTm m w) := by
  induction a generalizing k m <;> simp_all [subst,Fm.subst,Z3Source.under,bump,shiftUnder]

theorem witnessExact (s : SortTy) (w : Tm) (a : Fm) :
    subst s w 0 0 a = a.subst s 0 w := by rw [substExact,shiftTmZero]

def countersAlong (s wt : SortTy) : List SortTy → Nat × Nat
  | [] => (0,0)
  | q::qs =>
    let c := countersAlong s wt qs
    (bump s q c.1,bump wt q c.2)

theorem countersBound (s wt : SortTy) (path : List SortTy) :
    (countersAlong s wt path).1 ≤ path.length ∧ (countersAlong s wt path).2 ≤ path.length := by
  induction path with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t path ih =>
    have hh := ih.1
    have gg := ih.2
    simp only [countersAlong,bump,List.length_cons]
    constructor <;> split <;> omega

-- A binder of the witness sort alone shifts the witness but does not
-- change the substitution cutoff; a binder of the removed sort alone
-- shifts the cutoff without touching a distinct-sort witness.
theorem disjointBump {s wt : SortTy} (ne : s ≠ wt) (k m : Nat) :
    (bump s wt k,bump wt wt m) = (k,m+1) ∧
    (bump s s k,bump wt s m) = (k+1,m) := by
  have nt : wt ≠ s := fun h => ne h.symm
  simp [bump,ne,nt]

#print axioms witnessExact
#print axioms countersBound
end StockIndexedSourceSubstCounters
