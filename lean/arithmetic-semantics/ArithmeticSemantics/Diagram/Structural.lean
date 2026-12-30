import Std

import ArithmeticCalculus.Embedding

/-!
Structural rules for *existence of a checked stock derivation*. No deduction
theorem or admissibility of substitution into a proof is assumed. In particular
a shared side of a cut is assembled by the actual exchange, contraction and
weakening instructions of the source language.
-/
namespace Z3Source.Diagram
abbrev Signed := List Fm
def Fits (c : Ctx) (xs : Signed) := ∀ a ∈ xs, a.wf c = true
def SeqOf (b : Bool) (xs ys : Signed) : Seq := if b then ⟨xs,ys⟩ else ⟨ys,xs⟩
def Has (c : Ctx) (b : Bool) (xs ys : Signed) :=
  ∃ p : Pf, infer c p = some (SeqOf b xs ys)

abbrev Der (c : Ctx) (xs ys : Signed) := Has c true xs ys

variable {c : Ctx} {a : Fm} {xs ys zs us : Signed} {b : Bool}

theorem Fits.cons (ha : a.wf c = true) (h : Fits c xs) : Fits c (a::xs) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|ht
  · exact ha
  · exact h u ht

theorem Fits.append (h : Fits c xs) (g : Fits c ys) : Fits c (xs ++ ys) := by
  intro u hu
  exact (List.mem_append.mp hu).elim (h u) (g u)

theorem Fits.tail (h : Fits c (a::xs)) : Fits c xs :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem Has.dual (h : Has c b xs ys) : Has c (!b) ys xs := by cases b <;> exact h

theorem Has.add (h : Has c b xs ys) (ha : a.wf c = true) : Has c b (a::xs) ys := by
  obtain ⟨p,h⟩ := h
  cases b with
  | true => exact ⟨.wkL a p, by simp [infer,h,ha,SeqOf]⟩
  | false => exact ⟨.wkR a p, by simp [infer,h,ha,SeqOf]⟩

theorem Has.drop (h : Has c b (a::a::xs) ys) : Has c b (a::xs) ys := by
  obtain ⟨p,h⟩ := h
  cases b with
  | true => exact ⟨.ctrL p, by simp [infer,h,SeqOf]⟩
  | false => exact ⟨.ctrR p, by simp [infer,h,SeqOf]⟩

theorem slot (xs ys : Signed) (a : Fm) :
    insertAt? xs.length a (xs ++ ys) = some (xs ++ a::ys) := by
  induction xs <;> simp_all [insertAt?]

theorem Has.push (h : Has c b (a::(xs ++ zs)) ys) :
    Has c b (xs ++ a::zs) ys := by
  obtain ⟨p,h⟩ := h
  cases b with
  | true => exact ⟨.unfocusL xs.length p, by simp [infer,h,SeqOf,slot]⟩
  | false => exact ⟨.unfocusR xs.length p, by simp [infer,h,SeqOf,slot]⟩

theorem Has.cycle (h : Has c b (a::xs) ys) : Has c b (xs ++ [a]) ys :=
  Has.push (zs := []) (by simpa using h)

theorem Has.swap (h : Has c b (xs ++ zs) ys) : Has c b (zs ++ xs) ys := by
  induction xs generalizing zs with
  | nil => simpa using h
  | cons a xs ih =>
    have v : Has c b ((xs ++ zs) ++ [a]) ys := Has.cycle h
    rw [List.append_assoc] at v
    simpa using ih v

theorem Has.reuse (h : Has c b (a::xs) ys) (m : a ∈ xs) : Has c b xs ys := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  subst xs
  have v := Has.swap (Has.push (xs := l) h)
  change Has c b (a::a::(r ++ l)) ys at v
  simpa using Has.swap (xs := a::r) (Has.drop v)

theorem Has.front (h : Has c b xs ys) (g : Fits c zs) :
    Has c b (zs ++ xs) ys := by
  induction zs with
  | nil => exact h
  | cons z zs ih => exact (ih g.tail).add (g z (by simp))

theorem Has.thin (h : Has c b (xs ++ zs) ys) (u : xs ⊆ zs) : Has c b zs ys := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact ih (Has.reuse h (List.mem_append_right _ (u (by simp)))) (List.Subset.trans
      (List.subset_cons_of_subset _ (List.Subset.refl _)) u)

theorem Has.fit (h : Has c b xs ys) (e : Fits c zs) (u : xs ⊆ zs) : Has c b zs ys :=
  ((h.front e).swap).thin u

theorem adjust (h : Der c xs ys) (e : Fits c zs) (f : Fits c us)
    (u : xs ⊆ zs) (v : ys ⊆ us) : Der c zs us :=
  (((h.fit e u).dual).fit f v).dual

theorem cut (e : a.wf c = true) (p : Der c xs (a::ys)) (q : Der c (a::xs) ys) :
    Der c xs ys := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  exact ⟨.cut a p q,by simp [infer,hp,hq,e,SeqOf]⟩

end Z3Source.Diagram

