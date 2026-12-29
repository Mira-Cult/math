import GuardedSequent.Certificate.Printer

/-! Private unrun finite arithmetic exclusion for the actual target
literal Tree. No semantic Stock interpretation, normalization, or Cut
is invoked. Parameter a Nat assignment is unnecessary for a closed root;
all other expression constructors take default arithmetic value zero. -/
namespace StockArithmeticTerminal
open Z3Source RichGentzen RichGentzen.Signed

def value : E → Nat
  | .succ a => Nat.succ (value a)
  | .add a b => value a + value b
  | .mul a b => value a * value b
  | _ => 0

def bad : E → Bool
  | .bot => true
  | .eq a b => decide (value a ≠ value b)
  | .conj a b => bad a || bad b
  | _ => false

def badRow : Signed → Bool
  | .pos _ => false
  | .neg a => bad a

def badRoof (C : Br) : Bool := C.all badRow

theorem badPositive {C : Br} (h : badRoof C = true) (a : E) : pos a ∉ C := by
  intro hit
  have t := (List.all_eq_true.mp h) (pos a) hit
  simp [badRow] at t

theorem badNegative {C : Br} (h : badRoof C = true) {a : E} (hit : neg a ∈ C) :
    bad a = true := (List.all_eq_true.mp h) _ hit

theorem badCons {C : Br} {a : E} (h : badRoof C = true) (x : bad a = true) :
    badRoof (neg a::C) = true := by
  change (badRow (neg a) && badRoof C) = true
  simp [badRow,x,h]

theorem lineValue {k : Nat} {C : Br} (noPos : ∀ a, pos a ∉ C) (d : Line)
    (h : d.check k C = true) : value d.ends.1 = value d.ends.2 := by
  induction d with
  | hyp a b => exact False.elim (noPos _ (of_decide_eq_true h))
  | refl a => rfl
  | sym d ih => exact (ih h).symm
  | trans d e ih jh =>
    simp only [Line.check,Bool.and_eq_true,decide_eq_true_eq] at h
    have left := ih h.1.1
    have right := jh h.1.2
    rw [h.2] at left
    exact left.trans right
  | succ d ih => exact congrArg Nat.succ (ih h)
  | add d e ih jh =>
    simp only [Line.check,Bool.and_eq_true] at h
    change value d.ends.1 + value e.ends.1 = value d.ends.2 + value e.ends.2
    rw [ih h.1,jh h.2]
  | mul d e ih jh =>
    simp only [Line.check,Bool.and_eq_true] at h
    change value d.ends.1 * value e.ends.1 = value d.ends.2 * value e.ends.2
    rw [ih h.1,jh h.2]
  | inj a b d ih =>
    simp only [Line.check,Bool.and_eq_true,decide_eq_true_eq] at h
    have pe := ih h.1
    rw [h.2] at pe
    exact Nat.succ.inj pe
  | addZ a => simp [Line.ends,value]
  | addS a b =>
    change value a + Nat.succ (value b) = Nat.succ (value a + value b)
    exact Nat.add_succ _ _
  | mulZ a => simp [Line.ends,value]
  | mulS a b =>
    change value a * Nat.succ (value b) = value a * value b + value a
    exact Nat.mul_succ _ _

theorem noTree {k : Nat} (p : Tree) {C : Br} (badC : badRoof C = true) :
    p.check k C ≠ true := by
  induction p generalizing C with
  | bot =>
    intro h
    exact badPositive badC _ (of_decide_eq_true h)
  | clash x y =>
    intro h
    exact badPositive badC _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  | clashE d =>
    intro h
    have z := Bool.and_eq_true_iff.mp h
    have wrong := badNegative badC (of_decide_eq_true z.2)
    exact (of_decide_eq_true wrong) (lineValue (badPositive badC) d z.1)
  | impossible x d =>
    intro h
    have z := Bool.and_eq_true_iff.mp h
    have e : d.ends = (.succ x,.zero) := of_decide_eq_true z.2
    have valid := lineValue (badPositive badC) d z.1
    rw [e] at valid
    exact Nat.succ_ne_zero _ valid
  | notT a p ih =>
    intro h
    exact badPositive badC _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  | notF a p ih =>
    intro h
    have z : bad (.neg a) = true :=
      badNegative badC (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
    simp [bad] at z
  | andT a b p ih =>
    intro h
    exact badPositive badC _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  | andF a b p q ih jh =>
    intro h
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h
    have split : (bad a || bad b) = true := badNegative badC h.1.1
    rcases Bool.or_eq_true_iff.mp split with x | y
    · exact ih (badCons badC x) h.1.2
    · exact jh (badCons badC y) h.2
  | allT s a t p ih =>
    intro h
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact badPositive badC _ h.1.1
  | fresh s a n p ih =>
    intro h
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h
    have z : bad (.all s a) = true := badNegative badC h.1.1
    simp [bad] at z
  | betaT s a t p ih =>
    intro h
    exact badPositive badC _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  | betaF s a t p ih =>
    intro h
    have z : bad (.ap (.abs s a) t) = true :=
      badNegative badC (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
    simp [bad] at z

theorem noAudit {k : Nat} (p : Tree) {C : Br} (h : badRoof C = true) :
    p.audit k C = false := by
  cases e : p.audit k C with
  | false => rfl
  | true => exact False.elim (noTree p h (Bool.and_eq_true_iff.mp e).2)

theorem closedBot (k : Nat) (p : Tree) : p.audit k [neg .bot] = false :=
  noAudit p rfl

theorem badEq (x y : E) (different : value x ≠ value y) :
    badRoof [neg (E.equality .nat x y)] = true := by
  simp [badRoof,badRow,E.equality,bad,different]

theorem closedFalseEq (k : Nat) (p : Tree) (a b : NumTm)
    (different : value (num names a) ≠ value (num names b)) :
    p.audit k (translate (Ctx.empty k) ⟨[],[Fm.eq .nat (.num a) (.num b)]⟩) = false := by
  have h := noAudit (k := k) p (badEq _ _ different)
  simpa [translate,guards_empty,form,obj] using h

theorem zeroNeOne (k : Nat) (p : Tree) :
    p.audit k (translate (Ctx.empty k)
      ⟨[],[Fm.eq .nat (.num .zero) (.num (.succ .zero))]⟩) = false :=
  closedFalseEq k p .zero (.succ .zero) (by simp [num,value])

end StockArithmeticTerminal
