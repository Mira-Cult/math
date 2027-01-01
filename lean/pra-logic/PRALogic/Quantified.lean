import PRALogic.Completeness

/-! Quantified proof shell for the *same* first-order PRA signature.
Only derivable literal quantifier-free PRA matrices are arithmetic leaves;
quantified induction is not a rule. De Bruijn lifting takes care of
freshness, including when an existential witness is discharged. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Quantified
open Object

inductive Formula where
  | matrix (p : Fm)
  | imp (p q : Formula)
  | all (p : Formula)
  | ex (p : Formula)
  | bot

def liftSub (s : Nat → Tm) : Nat → Tm := extend (.var 0) (fun i => (s i).sub (fun j => .var (j+1)))

def Formula.sub (s : Nat → Tm) : Formula → Formula
  | .matrix p => .matrix (p.sub s)
  | .imp p q => .imp (p.sub s) (q.sub s)
  | .all p => .all (p.sub (liftSub s))
  | .ex p => .ex (p.sub (liftSub s))
  | .bot => .bot

def Formula.shift (p : Formula) := p.sub (fun j => .var (j+1))
def Formula.plug (p : Formula) (t : Tm) := p.sub (extend t Tm.var)
def Formula.neg (p : Formula) := Formula.imp p .bot

def shifted (Γ : List Formula) := Γ.map Formula.shift

def Formula.holds {M : Type} [Ops M] (ν : Nat → M) : Formula → Prop
  | .matrix p => p.holds ν
  | .imp p q => p.holds ν → q.holds ν
  | .all p => ∀ a : M, p.holds (extend a ν)
  | .ex p => ∃ a : M, p.holds (extend a ν)
  | .bot => False

variable {M : Type} [Ops M]

theorem liftVal (s : Nat → Tm) (ν : Nat → M) (a : M) :
    (fun i => (liftSub s i).val (extend a ν)) = extend a (fun i => (s i).val ν) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((s i).sub (fun j => .var (j+1))).val (extend a ν) = (s i).val ν
    rw [Tm.valSub]
    rfl

theorem Formula.holdsSub (p : Formula) (s : Nat → Tm) (ν : Nat → M) :
    (p.sub s).holds ν ↔ p.holds (fun i => (s i).val ν) := by
  induction p generalizing s ν with
  | matrix p => exact Fm.holdsSub _ _ _
  | bot => rfl
  | imp p q ihp ihq => simp only [sub,holds,ihp,ihq]
  | all p ih => simp only [sub,holds,ih,liftVal]
  | ex p ih => simp only [sub,holds,ih,liftVal]

theorem Formula.holdsShift (p : Formula) (ν : Nat → M) (a : M) :
    p.shift.holds (extend a ν) ↔ p.holds ν := p.holdsSub _ _

theorem Formula.holdsPlug (p : Formula) (t : Tm) (ν : Nat → M) :
    (p.plug t).holds ν ↔ p.holds (extend (t.val ν) ν) := by
  rw [plug,p.holdsSub]
  have e : (fun i => (extend t Tm.var i).val ν) = extend (t.val ν) ν := by
    funext i
    cases i <;> rfl
  rw [e]

inductive Derives : List Formula → Formula → Prop where
  | hyp {Γ p} (h : p ∈ Γ) : Derives Γ p
  | matrix {Γ p} (h : Object.Derives plain [] p) : Derives Γ (.matrix p)
  | matrixCut {Γ p q} (h : Object.Derives plain [p] q) (a : Derives Γ (.matrix p)) :
      Derives Γ (.matrix q)
  | matrixRule {Γ Δ p} (h : Object.Derives plain Δ p)
      (a : ∀ q∈Δ, Derives Γ (.matrix q)) : Derives Γ (.matrix p)
  | impI {Γ p q} (h : Derives (p::Γ) q) : Derives Γ (.imp p q)
  | impE {Γ p q} (h : Derives Γ (.imp p q)) (a : Derives Γ p) : Derives Γ q
  | allI {Γ p} (h : Derives (shifted Γ) p) : Derives Γ (.all p)
  | allE {Γ p} (h : Derives Γ (.all p)) (t : Tm) : Derives Γ (p.plug t)
  | exI {Γ p} (t : Tm) (h : Derives Γ (p.plug t)) : Derives Γ (.ex p)
  | exE {Γ p q} (h : Derives Γ (.ex p)) (k : Derives (p::shifted Γ) q.shift) : Derives Γ q
  | classical {Γ p} (h : Derives (p.neg::Γ) .bot) : Derives Γ p
  | botE {Γ p} (h : Derives Γ .bot) : Derives Γ p

def Assumes (Γ : List Formula) (ν : Nat → M) := ∀ p ∈ Γ, p.holds ν

theorem shiftedAssumes {Γ : List Formula} {ν : Nat → M} (h : Assumes Γ ν) (a : M) :
    Assumes (shifted Γ) (extend a ν) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (q.holdsShift ν a).mpr (h q hq)

variable [Model M]

theorem sound {Γ : List Formula} {p : Formula} (d : Derives Γ p) (ν : Nat → M)
    (h : Assumes Γ ν) : p.holds ν := by
  induction d generalizing ν with
  | hyp hmem => exact h _ hmem
  | matrix d => exact Object.sound d (fun _ h => False.elim h) ν (by simp [Object.Assume])
  | matrixCut d a ih =>
    apply Object.sound d (fun _ h => False.elim h) ν
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact ih ν h
  | matrixRule d a ih =>
    apply Object.sound d (fun _ h => False.elim h) ν
    intro q hq
    exact ih q hq ν h
  | impI d ih =>
    intro a
    exact ih ν (fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ a) (h q))
  | impE d a ih ia => exact ih ν h (ia ν h)
  | allI d ih => intro a; exact ih _ (shiftedAssumes h a)
  | allE d t ih => exact (Formula.holdsPlug _ _ _).mpr (ih ν h (t.val ν))
  | exI t d ih => exact ⟨t.val ν,(Formula.holdsPlug _ _ _).mp (ih ν h)⟩
  | exE d k ih ik =>
    obtain ⟨a,ha⟩ := ih ν h
    apply (Formula.holdsShift _ ν a).mp
    exact ik _ (fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ ha) (shiftedAssumes h a q))
  | classical d ih =>
    apply Classical.byContradiction
    intro hn
    exact ih ν (fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hn) (h q))
  | botE d ih => exact False.elim (ih ν h)

/-- Quantifier introduction and elimination give the original matrix
proof theory exactly, for conclusions in its original grammar. -/
theorem matrixExact (p : Fm) : Derives [] (.matrix p) ↔ Object.Derives plain [] p := by
  constructor
  · intro d
    apply Object.complete
    intro M o m _ ν _
    exact sound d ν (by simp [Assumes])
  · exact Derives.matrix

#print axioms Formula.holdsSub
#print axioms sound
#print axioms matrixExact
end Aperture.PRA.Quantified
