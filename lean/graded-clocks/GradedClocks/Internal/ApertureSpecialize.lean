import GradedClocks.Internal.ApertureSyntax

/-! Hereditary specialization for β-normal unary F₃. There are separate
indices for proper and operator binders. The inserted constructor has one
proper parameter, so reducing its application needs only a proper graft.
The width pass can still read an already authored result directly. -/
namespace Aperture.Syntax
open Width

def shift (cut byN i : Nat) := if i < cut then i else i + byN

def weaken (p o : Nat) : Nat → Nat → Proper → Proper
  | _, _, .ground => .ground
  | c, _, .var i => .var (shift c p i)
  | c, d, .app f v => .app (shift d o f) (weaken p o c d v)
  | c, d, .arr u v => .arr (weaken p o c d u) (weaken p o c d v)
  | c, d, .all false u => .all false (weaken p o (c+1) d u)
  | c, d, .all true u => .all true (weaken p o c (d+1) u)

def lower (cut i : Nat) := if cut < i then i-1 else i

def insert (x : Proper) : Nat → Nat → Proper → Proper
  | _, _, .ground => .ground
  | p, o, .var i => if p = i then weaken p o 0 0 x else .var (lower p i)
  | p, o, .app f v => .app f (insert x p o v)
  | p, o, .arr u v => .arr (insert x p o u) (insert x p o v)
  | p, o, .all false u => .all false (insert x (p+1) o u)
  | p, o, .all true u => .all true (insert x p (o+1) u)

def instantiate (a : Proper) : Nat → Nat → Proper → Proper
  | _, _, .ground => .ground
  | _, _, .var i => .var i
  | p, o, .app f v =>
    let actual := instantiate a p o v
    if o = f then insert actual 0 0 (weaken p o 1 0 a)
    else .app (lower o f) actual
  | p, o, .arr u v => .arr (instantiate a p o u) (instantiate a p o v)
  | p, o, .all false u => .all false (instantiate a (p+1) o u)
  | p, o, .all true u => .all true (instantiate a p (o+1) u)

def normalize (a : Argument) (u : Proper) :=
  if a.operator then instantiate a.body 0 0 u else insert a.body 0 0 u

theorem shape (b : Bool) (n : Option Nat) (u : Proper) :
    unmark (mark b n u) = plain u := by
  induction u generalizing n with
  | all k u ih => cases k <;> simp [plain,mark,unmark,ih]
  | _ => simp_all [plain,mark,unmark]

theorem weakenPlain (p o c d : Nat) (u : Proper) :
    plain (weaken p o c d u) = plain u := by
  unfold plain
  induction u generalizing c d with
  | all k u ih => cases k <;> simp [weaken,mark,ih]
  | _ => simp_all [weaken,mark]

-- Proper parameter n is strictly below the cutoff, even under binders.
theorem keepParam (p o c d n : Nat) (h : n < c) (u : Proper) :
    mark false (some n) (weaken p o c d u) = mark false (some n) u := by
  induction u generalizing c d n with
  | var i =>
    simp [weaken,mark,shift]
    split
    · rfl
    · simp [beq_eq_false_iff_ne.mpr (show n ≠ i+p by omega), beq_eq_false_iff_ne.mpr (show n ≠ i by omega)]
  | all k u ih =>
    cases k <;> simp [weaken,mark] <;> apply ih <;> omega
  | _ => simp_all [weaken,mark]

theorem insertShape (x : Proper) (p o : Nat) (u : Proper) :
    plain (insert x p o u) = unmark (plug (plain x) (mark false (some p) u)) := by
  induction u generalizing p o with
  | var i =>
    by_cases e : p = i
    · simp only [insert,ite_eq_left e,weakenPlain]
      simp [mark,plug,e,show unmark (plain x) = plain x from shape false none x]
    · simp [insert,e,plain,mark,plug,unmark]
  | all k u ih =>
    cases k <;> simp [insert,plain,mark,plug,unmark] <;> exact ih _ _
  | _ => simp_all [plain,insert,mark,plug,unmark]

theorem plugUnmark (x u : Ty) : unmark (plug (unmark x) u) = unmark (plug x u) := by
  have idem : unmark (unmark x) = unmark x := by induction x <;> simp_all [unmark]
  induction u with
  | var b => cases b <;> simp [plug,idem]
  | _ => simp_all [plug,unmark]

theorem instantiateShape (a : Proper) (p o : Nat) (u : Proper) :
    plain (instantiate a p o u) =
      unmark (subst (mark false (some 0) a) (mark true (some o) u)) := by
  induction u generalizing p o with
  | app f v ih =>
    by_cases e : o = f
    · subst f
      simp only [instantiate,ite_true,insertShape,keepParam p o 1 0 0 (by decide)]
      simp [mark,Width.subst,ih,plugUnmark]
    · simp [instantiate,e,beq_eq_false_iff_ne.mpr e,plain,mark,Width.subst,unmark]
      exact ih _ _
  | all k u ih =>
    cases k <;> simp [instantiate,plain,mark,Width.subst,unmark] <;> exact ih _ _
  | _ => simp_all [plain,instantiate,mark,Width.subst,unmark]

def specializeAt (u : Proper) (a : Argument) : Specialize where
  body := u
  arg := a
  result := normalize a u
  normalized := by
    change unmark (mark false none _) = _
    rw [shape]
    cases a with
    | proper x => exact insertShape x 0 0 u
    | lambda b => exact instantiateShape b 0 0 u
    | bare f => exact instantiateShape (.app f (.var 0)) 0 0 u

def specialized (ctx : List Proper) (u : Proper) (a : Argument) : Judgment :=
  ⟨ctx,normalize a u,some (specializeAt u a)⟩

def Scoped (p o : Nat) : Proper → Prop
  | .ground => True
  | .var i => i < p
  | .app f u => f < o ∧ Scoped p o u
  | .arr u v => Scoped p o u ∧ Scoped p o v
  | .all false u => Scoped (p+1) o u
  | .all true u => Scoped p (o+1) u

theorem weakenScoped {u : Proper} {p o c d : Nat} (s : Scoped p o u)
    (pc : c ≤ p) (od : d ≤ o) (m n : Nat) :
    Scoped (p+m) (o+n) (weaken m n c d u) := by
  induction u generalizing c d p o with
  | ground => trivial
  | var i => simp [Scoped,weaken,shift] at *; split <;> omega
  | app f u ih =>
    simp only [Scoped,weaken] at *
    exact ⟨by unfold shift; split <;> omega,ih s.2 pc od⟩
  | arr u v ih jh => exact ⟨ih s.1 pc od,jh s.2 pc od⟩
  | all k u ih =>
    cases k <;> simp only [Scoped,weaken] at *
    · rw [Nat.add_right_comm p m 1]
      exact ih s (by omega) od
    · rw [Nat.add_right_comm o n 1]
      exact ih s pc (by omega)

theorem insertScoped {x u : Proper} {p o c d : Nat} (sx : Scoped p o x)
    (su : Scoped (p+c+1) (o+d) u) : Scoped (p+c) (o+d) (insert x c d u) := by
  induction u generalizing c d with
  | ground => trivial
  | var i =>
    rw [insert]
    split
    · exact weakenScoped sx (Nat.zero_le _) (Nat.zero_le _) c d
    · simp only [Scoped,lower] at *; split <;> omega
  | app f u ih => exact ⟨su.1,ih su.2⟩
  | arr u v ih jh => exact ⟨ih su.1,jh su.2⟩
  | all k u ih =>
    cases k <;> simp only [Scoped,insert] at *
    · exact ih (c := c+1) (d := d) su
    · exact ih (c := c) (d := d+1) su

theorem instantiateScoped {a u : Proper} {p o c d : Nat} (sa : Scoped (p+1) o a)
    (su : Scoped (p+c) (o+d+1) u) : Scoped (p+c) (o+d) (instantiate a c d u) := by
  induction u generalizing c d with
  | ground => trivial
  | var i => exact su
  | app f u ih =>
    simp only [Scoped,instantiate] at su ⊢
    split
    · have ha := weakenScoped sa (show 1 ≤ p+1 by omega) (Nat.zero_le _) c d
      rw [Nat.add_right_comm p 1 c] at ha
      exact insertScoped (ih su.2) (c := 0) (d := 0) ha
    · exact ⟨by unfold lower; split <;> omega,ih su.2⟩
  | arr u v ih jh => exact ⟨ih su.1,jh su.2⟩
  | all k u ih =>
    cases k <;> simp only [Scoped,instantiate] at *
    · exact ih (c := c+1) (d := d) su
    · exact ih (c := c) (d := d+1) su

def Argument.ScopedAt (p o : Nat) (a : Argument) :=
  Scoped (if a.operator then p+1 else p) o a.body

theorem normalizeScoped {a : Argument} {u : Proper} {p o : Nat}
    (sa : a.ScopedAt p o) (su : Scoped p o (.all a.operator u)) :
    Scoped p o (normalize a u) := by
  cases a with
  | proper x => exact insertScoped (p := p) (o := o) (c := 0) (d := 0) sa su
  | lambda b | bare b => exact instantiateScoped (p := p) (o := o) (c := 0) (d := 0) sa su

-- Under both binders the outer constructor and its free argument shift.
-- The formal parameter receives the locally bound proper variable.
example : normalize (.lambda (.app 0 (.arr (.var 0) (.var 1))))
    (.all true (.all false (.app 1 (.var 0)))) =
    .all true (.all false (.app 1 (.arr (.var 0) (.var 1)))) := rfl

example : normalize (.bare 0) (.all true (.app 1 (.app 0 (.var 0)))) =
    .all true (.app 1 (.app 0 (.var 0))) := rfl

#print axioms specializeAt
#print axioms normalizeScoped

-- A subexpression is indexed by the number of intervening binders of each kind.
inductive Inside : Proper → Nat → Nat → Proper → Nat → Nat → Prop where
  | here (u p o) : Inside u p o u p o
  | app {u p o v c d f} : Inside u p o v c d → Inside u p o (.app f v) c d
  | left {u p o v c d w} : Inside u p o v c d → Inside u p o (.arr v w) c d
  | right {u p o v c d w} : Inside u p o v c d → Inside u p o (.arr w v) c d
  | proper {u p o v c d} : Inside u p o v (c+1) d → Inside u p o (.all false v) c d
  | operator {u p o v c d} : Inside u p o v c (d+1) → Inside u p o (.all true v) c d

def selected (b : Bool) (p o : Nat) := some (if b then o else p)

theorem insideMark {u p o v c d} (h : Inside u p o v c d) (b : Bool) :
    Part (mark b (selected b p o) u) (mark b (selected b c d) v) := by
  induction h with
  | here => exact .here _
  | app _ ih => exact .app ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | proper _ ih | operator _ ih => cases b <;> exact .all ih

def imageAt (a : Argument) (p o : Nat) (u : Proper) :=
  if a.operator then instantiate a.body p o u else insert a.body p o u

theorem imageSize (a : Argument) (p o : Nat) (u : Proper) :
    size (imageAt a p o u) =
      let w := mark a.operator (selected a.operator p o) u
      if a.operator then specialize a.shape w else graft (size a.body) w := by
  have hp (v : Proper) : size v = height (plain v) := (markHeight false none v).symm
  rw [hp (imageAt a p o u)]
  unfold imageAt
  cases a with
  | proper x =>
    change height (plain (insert x p o u)) = graft (size x) (mark false (some p) u)
    rw [insertShape,unmarkHeight,plugHeight,← hp]
  | lambda b | bare b =>
    simp only [Argument.operator,ite_true,instantiateShape,unmarkHeight,substHeight]
    rfl

theorem subexpression {u v : Proper} {p o H : Nat} {a : Argument}
    (path : Inside u p o v 0 0) (hv : size v ≤ H) (ha : size a.body ≤ H)
    (hr : size (normalize a v) ≤ H) : size (imageAt a p o u) ≤ 2*H := by
  have sub := insideMark path a.operator
  have small := sub.small
  rw [markHeight,markHeight] at small
  change size (imageAt a 0 0 v) ≤ H at hr
  rw [imageSize] at hr ⊢
  dsimp only
  dsimp only at hr
  split <;> rename_i e
  · rw [ite_eq_left e] at hr
    exact subresult sub (by rw [markHeight]; exact hv)
      (by unfold Argument.shape; rw [markHeight]; exact ha) hr
  · have h := graftBound (size a.body) (mark a.operator (selected a.operator p o) u)
    rw [markHeight] at h
    omega

#print axioms subexpression
end Aperture.Syntax
