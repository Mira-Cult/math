import Std

namespace ParameterFreeReaders.Buchholz.ID

/-- Numerical terms of the relational first-order presentation. Primitive
recursive functions can be represented by their graph predicates; the
successor constructor is retained for literal numerical induction. -/
inductive NTerm where
  | var (n : Nat)
  | shifted (n offsetPred : Nat)  -- variable plus offsetPred+1
  | num (n : Nat)
  deriving DecidableEq, Repr

def NTerm.add : NTerm → Nat → NTerm
  | t,0 => t
  | .var n,k+1 => .shifted n k
  | .shifted n j,k+1 => .shifted n (j+k+1)
  | .num n,k+1 => .num (n+k+1)

def NTerm.succ (t : NTerm) : NTerm := t.add 1

def NTerm.rename (f : Nat → Nat) : NTerm → NTerm
  | .var n => .var (f n)
  | .shifted n k => .shifted (f n) k
  | .num n => .num n

def NTerm.subst (f : Nat → NTerm) : NTerm → NTerm
  | .var n => f n
  | .shifted n k => (f n).add (k+1)
  | .num n => .num n

def NTerm.need : NTerm → Nat
  | .var n | .shifted n _ => n+1
  | .num _ => 0

def NTerm.eval (e : Nat → Nat) : NTerm → Nat
  | .var n => e n
  | .shifted n k => e n+k+1
  | .num n => n

def renLift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n+1

def subLift (f : Nat → NTerm) : Nat → NTerm
  | 0 => .var 0
  | n+1 => (f n).rename Nat.succ

def argSub (t : NTerm) : Nat → NTerm
  | 0 => t
  | n+1 => .var n

/-- Negation-normal-form finite ID language. The natural-number predicate
identifier is also its level; a finite bank is ordered by declaration. -/
inductive Formula where
  | arith (symbol : Nat) (args : List NTerm) (positive : Bool)
  | row (level : Nat) (argument : NTerm) (positive : Bool)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | all (a : Formula)
  | ex (a : Formula)
  deriving DecidableEq, Repr

def Formula.neg : Formula → Formula
  | .arith s args pos => .arith s args (!pos)
  | .row i t pos => .row i t (!pos)
  | .conj a b => .disj a.neg b.neg
  | .disj a b => .conj a.neg b.neg
  | .all a => .ex a.neg
  | .ex a => .all a.neg

theorem Formula.neg_neg (p : Formula) : p.neg.neg=p := by
  induction p <;> simp [neg, *]

def Formula.rank : Formula → Nat
  | .arith .. | .row .. => 0
  | .conj a b | .disj a b => max a.rank b.rank+1
  | .all a | .ex a => a.rank+1

theorem Formula.rank_neg (p : Formula) : p.neg.rank=p.rank := by
  induction p <;> simp [rank,neg, *]

def Formula.rename (f : Nat → Nat) : Formula → Formula
  | .arith s args pos => .arith s (args.map (NTerm.rename f)) pos
  | .row i t pos => .row i (t.rename f) pos
  | .conj a b => .conj (a.rename f) (b.rename f)
  | .disj a b => .disj (a.rename f) (b.rename f)
  | .all a => .all (a.rename (renLift f))
  | .ex a => .ex (a.rename (renLift f))

def Formula.subst (f : Nat → NTerm) : Formula → Formula
  | .arith s args pos => .arith s (args.map (NTerm.subst f)) pos
  | .row i t pos => .row i (t.subst f) pos
  | .conj a b => .conj (a.subst f) (b.subst f)
  | .disj a b => .disj (a.subst f) (b.subst f)
  | .all a => .all (a.subst (subLift f))
  | .ex a => .ex (a.subst (subLift f))

def Formula.at (p : Formula) (t : NTerm) : Formula := p.subst (argSub t)

theorem Formula.rank_subst (p : Formula) (f : Nat → NTerm) :
    (p.subst f).rank=p.rank := by
  induction p generalizing f <;> simp [subst,rank, *]

theorem Formula.neg_subst (p : Formula) (f : Nat → NTerm) :
    p.neg.subst f=(p.subst f).neg := by
  induction p generalizing f <;> simp [subst,neg, *]

def Formula.need : Formula → Nat
  | .arith _ args _ => args.foldl (fun n t => max n t.need) 0
  | .row _ t _ => t.need
  | .conj a b | .disj a b => max a.need b.need
  | .all a | .ex a => a.need-1

/-- L_i contains only strictly earlier row names. Pos_i permits the new
row i, positively only. -/
def Formula.lower (i : Nat) : Formula → Prop
  | .arith .. => True
  | .row j _ _ => j<i
  | .conj a b | .disj a b => a.lower i ∧ b.lower i
  | .all a | .ex a => a.lower i

def Formula.pos (i : Nat) : Formula → Prop
  | .arith .. => True
  | .row j _ positive => j<i ∨ (j=i ∧ positive=true)
  | .conj a b | .disj a b => a.pos i ∧ b.pos i
  | .all a | .ex a => a.pos i

theorem Formula.lower_neg (p : Formula) (i : Nat) : p.neg.lower i ↔ p.lower i := by
  induction p <;> simp [neg,lower, *]

theorem Formula.lower_pos (p : Formula) (i : Nat) (h : p.lower i) : p.pos i := by
  induction p with
  | arith => trivial
  | row => exact Or.inl h
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

theorem Formula.lower_mono (p : Formula) {i j : Nat} (hij : i≤j) (h : p.lower i) :
    p.lower j := by
  induction p with
  | arith => trivial
  | row => exact Nat.lt_of_lt_of_le h hij
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

theorem Formula.pos_lower (p : Formula) {i j : Nat} (hij : i<j) (h : p.pos i) :
    p.lower j := by
  induction p with
  | arith => trivial
  | row k t p =>
    change k<i ∨ (k=i ∧ p=true) at h
    change k<j
    omega
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

theorem Formula.pos_mono (p : Formula) {i j : Nat} (hij : i≤j) (h : p.pos i) :
    p.pos j := by
  by_cases he : i=j
  · simpa [he] using h
  · exact lower_pos p j (pos_lower p (by omega) h)

theorem Formula.pos_subst (p : Formula) (i : Nat) (f : Nat → NTerm) :
    (p.subst f).pos i ↔ p.pos i := by
  induction p generalizing f <;> simp [subst,pos, *]

theorem Formula.lower_subst (p : Formula) (i : Nat) (f : Nat → NTerm) :
    (p.subst f).lower i ↔ p.lower i := by
  induction p generalizing f <;> simp [subst,lower, *]

/-- Capture-safe substitution of the unary formula F for row i.
Under numerical binders, increase the free parameter indices of F but
keep its argument slot unchanged. -/
def Formula.replace (p : Formula) (i : Nat) (F : Formula) : Formula :=
  match p with
  | .arith s args pos => .arith s args pos
  | .row j t pos =>
    if j=i then if pos then F.at t else (F.at t).neg
    else .row j t pos
  | .conj a b => .conj (a.replace i F) (b.replace i F)
  | .disj a b => .disj (a.replace i F) (b.replace i F)
  | .all a => .all (a.replace i (F.rename (renLift Nat.succ)))
  | .ex a => .ex (a.replace i (F.rename (renLift Nat.succ)))

theorem Formula.lower_rename (p : Formula) (i : Nat) (f : Nat → Nat) :
    (p.rename f).lower i ↔ p.lower i := by
  induction p generalizing f <;> simp [rename,lower, *]

theorem Formula.pos_rename (p : Formula) (i : Nat) (f : Nat → Nat) :
    (p.rename f).pos i ↔ p.pos i := by
  induction p generalizing f <;> simp [rename,pos, *]

theorem Formula.replaceLower (p F : Formula) (i : Nat) (hp : p.lower i) :
    p.replace i F=p := by
  induction p generalizing F with
  | arith => rfl
  | row j t pos =>
    have h : j<i := hp
    simp [replace,show j≠i by omega]
  | conj a b ia ib | disj a b ia ib => simp [replace,ia _ hp.1,ib _ hp.2]
  | all a ia | ex a ia => simp [replace,ia _ hp]

theorem Formula.replacePositiveLower (p F : Formula) (i : Nat)
    (hp : p.pos i) (hf : F.lower i) : (p.replace i F).lower i := by
  induction p generalizing F with
  | arith => trivial
  | row j t pos =>
    change j<i ∨ (j=i ∧ pos=true) at hp
    rcases hp with h|⟨rfl,rfl⟩
    · simpa [replace,show j≠i by omega,lower] using h
    · simpa [replace,Formula.at,lower_subst] using hf
  | conj a b ia ib | disj a b ia ib => exact ⟨ia F hp.1 hf,ib F hp.2 hf⟩
  | all a ia | ex a ia => exact ia _ hp ((lower_rename _ _ _).mpr hf)

abbrev Sequent := List Formula

def Sequent.remove (Γ Δ : Sequent) : Sequent :=
  Γ.filter (fun p => !Δ.contains p)

def Sequent.selectedReplace (Γ Pi : Sequent) (i : Nat) (F : Formula) : Sequent :=
  Γ.remove Pi ++ Pi.map (fun p=>p.replace i F)

/-- Each row bank gives the actual positive defining unary formula. -/
structure Bank where
  operators : List Formula
  positive : ∀ (i : Nat) (A : Formula), operators[i]?=some A → A.pos i

#print axioms Formula.replacePositiveLower
#print axioms Formula.neg_subst

end ParameterFreeReaders.Buchholz.ID
