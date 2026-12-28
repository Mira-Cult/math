import ArithmeticCalculus.Embedding

/-!
Finite support of a proof in the union of the static finite-sort calculi.
This is about the *stock checker* and not about arbitrary infinitary proofs,
variable universe levels, or a uniform reflection principle.
-/
namespace Z3Source.Support

def slots (s : SortTy) := s.level + 1

def term : Tm → Nat
  | .num _ => 1
  | .setVar x _ => slots (.set x)

def formula : Fm → Nat
  | .bot => 0
  | .eq s x y => max (slots s) (max (term x) (term y))
  | .mem s x y => max (slots (.set s)) (max (term x) (term y))
  | .neg a => formula a
  | .imp a b | .and a b | .or a b => max (formula a) (formula b)
  | .all s a | .ex s a => max (slots s) (formula a)

def formulas : List Fm → Nat
  | [] => 0
  | a :: l => max (formula a) (formulas l)

def side (q : Seq) := max (formulas q.ant) (formulas q.suc)

-- Include the side sequents of the eigenrules, nonprincipal operands,
-- cut formulas, comprehension at the *target* sort and equality motives.
def proof : Pf → Nat
  | .id a => formula a
  | .botL => 0
  | .wkL a p | .wkR a p | .andL1 a p | .andL2 a p | .orR1 a p | .orR2 a p =>
    max (formula a) (proof p)
  | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p | .negL p | .negR p | .impR p => proof p
  | .cut a p r => max (formula a) (max (proof p) (proof r))
  | .impL p r | .andR p r | .orL p r => max (proof p) (proof r)
  | .allL s a x p | .exR s a x p =>
    max (slots s) (max (formula a) (max (term x) (proof p)))
  | .allR s a q p | .exL s a q p =>
    max (slots s) (max (formula a) (max (side q) (proof p)))
  | .comp e a => max (slots (.set e)) (formula a)
  | .ext e => slots (.set e)
  | .ind a => max 1 (formula a)
  | .eqRefl s x => max (slots s) (term x)
  | .eqSubst s x y a => max (slots s) (max (term x) (max (term y) (formula a)))
  | .pa _ => 1

structure Agree (k : Nat) (c d : Ctx) : Prop where
  left : k ≤ c.length
  right : k ≤ d.length
  same : c.take k = d.take k

variable {k : Nat} {c d : Ctx}

theorem Agree.ok (h : Agree k c d) {s} (b : slots s ≤ k) :
    c.allows s = d.allows s := by
  have l : s.level < c.length := Nat.le_trans b h.left
  have r : s.level < d.length := Nat.le_trans b h.right
  simp [Ctx.allows,l,r]

theorem Agree.depth (h : Agree k c d) {s} (b : slots s ≤ k) :
    c.depth s = d.depth s := by
  have e := congrArg (fun l : List Nat => l[s.level]?) h.same
  have lt : s.level < k := b
  simp only [List.getElem?_take,lt,↓reduceIte] at e
  simp only [Ctx.depth,List.getD_eq_getElem?_getD,e]

theorem incTake (j k : Nat) (c : Ctx) :
    (incAt j c).take k = incAt j (c.take k) := by
  induction c generalizing j k with
  | nil => simp [incAt]
  | cons n l ih => cases j <;> cases k <;> simp [incAt,ih]

theorem Agree.push (h : Agree k c d) (s : SortTy) : Agree k (c.push s) (d.push s) :=
  ⟨by simpa only [Ctx.push_length] using h.left,
   by simpa only [Ctx.push_length] using h.right,
   by simp only [Ctx.push,incTake,h.same]⟩

theorem numWF (h : Agree k c d) (b : 1 ≤ k) (x : NumTm) : x.wf c = x.wf d := by
  have ok := h.ok (s := .nat) b
  have e := h.depth (s := .nat) b
  induction x <;> simp_all only [NumTm.wf]

theorem termWF (h : Agree k c d) {x} (b : term x ≤ k) : x.wf c = x.wf d := by
  cases x with
  | num n => exact numWF h b n
  | setVar s i =>
    simp only [Tm.wf,h.ok (s := .set s) b,h.depth (s := .set s) b]

theorem termHas (h : Agree k c d) {x} (b : term x ≤ k) (s) : x.has c s = x.has d s := by
  simp only [Tm.has,termWF h b]

theorem fmWF (h : Agree k c d) {a} (b : formula a ≤ k) : a.wf c = a.wf d := by
  induction a generalizing c d with
  | bot => rfl
  | eq s x y | mem s x y =>
    simp only [formula,Nat.max_le] at b
    simp only [Fm.wf,h.ok b.1,termHas h b.2.1,termHas h b.2.2]
  | neg a ih => exact ih h b
  | imp a b' i j | and a b' i j | or a b' i j =>
    simp only [formula,Nat.max_le] at b
    simp only [Fm.wf,i h b.1,j h b.2]
  | all s a ih | ex s a ih =>
    simp only [formula,Nat.max_le] at b
    simp only [Fm.wf,h.ok b.1,ih (h.push s) b.2]

theorem listWF (h : Agree k c d) {l} (b : formulas l ≤ k) :
    l.all (Fm.wf c) = l.all (Fm.wf d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [formulas,Nat.max_le] at b
    simp only [List.all,fmWF h b.1,ih b.2]

theorem seqWF (h : Agree k c d) {q} (b : side q ≤ k) : q.wf c = q.wf d := by
  simp only [side,Nat.max_le] at b
  simp only [Seq.wf,listWF h b.1,listWF h b.2]

theorem sameCheck (h : Agree k c d) {p} (b : proof p ≤ k) :
    infer c p = infer d p := by
  induction p generalizing c d with
  | id a => simp only [infer,fmWF h (a := a) b]
  | botL => rfl
  | wkL a p ih | wkR a p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,fmWF h b.1,ih h b.2]
  | ctrL p ih | ctrR p ih | unfocusL _ p ih | unfocusR _ p ih
  | negL p ih | negR p ih | impR p ih =>
    simp only [infer,ih h b]
  | cut a p r i j =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,fmWF h b.1,i h b.2.1,j h b.2.2]
  | impL p r i j | andR p r i j | orL p r i j =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,i h b.1,j h b.2]
  | allL s a x p i | exR s a x p i =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok b.1,fmWF (h.push s) b.2.1,termHas h b.2.2.1,i h b.2.2.2]
  | allR s a q p i | exL s a q p i =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok b.1,fmWF (h.push s) b.2.1,seqWF h b.2.2.1,i (h.push s) b.2.2.2]
  | comp s a =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok b.1,fmWF (h.push s) b.2]
  | ext s => simp only [infer,h.ok (s := .set s) b]
  | ind a =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok (s := .nat) b.1,fmWF (h.push .nat) b.2]
  | eqRefl s x =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok b.1,termHas h b.2]
  | eqSubst s x y a =>
    simp only [proof,Nat.max_le] at b
    simp only [infer,h.ok b.1,termHas h b.2.1,termHas h b.2.2.1,fmWF (h.push s) b.2.2.2]
  | pa _ => simp only [infer,h.ok (s := .nat) b]

def level (p : Pf) := max 3 (proof p)
def inferOmega (p : Pf) := infer (Ctx.empty (level p)) p

theorem above (p : Pf) (k : Nat) (b : level p ≤ k) :
    infer (Ctx.empty k) p = inferOmega p := by
  apply sameCheck (k := level p) _ (Nat.le_max_right _ _)
  refine ⟨by simpa [Ctx.empty] using b,by simp [Ctx.empty],?_⟩
  simp [Ctx.empty,List.take_replicate,Nat.min_eq_left b]

theorem liftCheck {p : Pf} {q : Seq} {i j : Nat} (h : infer (Ctx.empty i) p = some q)
    (e : i ≤ j) : infer (Ctx.empty j) p = some q := by
  induction e with
  | refl => exact h
  | step _ ih => simpa [Ctx.empty,Ctx.embedNext,List.replicate_succ'] using infer_embedNext ih

theorem finiteSupport (p : Pf) (q : Seq) :
    inferOmega p = some q ↔ ∃ i, infer (Ctx.empty i) p = some q := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨i,h⟩
    rw [← above p (max i (level p)) (Nat.le_max_right _ _)]
    exact liftCheck h (Nat.le_max_left _ _)

#print axioms sameCheck
#print axioms finiteSupport
end Z3Source.Support
