import OriginalSeedRecoder.Arithmetic.PRAEvery

/-!
A pool carries its declared width beside the values. The annotation spine
is parallel to the private and public spines, but is not part of either.
Access uses the exact ordinal position, not equality of a slot's contents.
-/
namespace Aperture.PRA.Pool
open Bridge Exec Rows

variable {M : Type} [Ops M] [Model M] {k : Nat}
variable {R : M → M → M → Prop} {l m a x y t i : M}

structure Tracks (R : M → M → M → Prop) (l m a : M) : Prop where
  pWidth : F l = width (G l)
  vWidth : F m = width (G m)
  pLength : F l = width a
  vLength : F m = width a
  slots : ∀ i, i <ₚ width a → R (slot i (G l)) (slot i (G m)) (slot i a)

omit [Model M] in
theorem Tracks.agree (h : Tracks R l m a) : F m = F l := h.vLength.trans h.pLength.symm

theorem Tracks.empty (R : M → M → M → Prop) : Tracks R Z Z Z := by
  constructor
  · rw [fstZ,sndZ,widthNil]
  · rw [fstZ,sndZ,widthNil]
  · rw [fstZ,widthNil]
  · rw [fstZ,widthNil]
  · intro i hi;rw [widthNil] at hi;exact False.elim (noSuccZ _ hi)

theorem Tracks.cons (h : Tracks R l m a) (e : R x y t) :
    Tracks R (prepend x l) (prepend y m) (consN t a) := by
  unfold prepend
  constructor
  · rw [fstPair,sndPair,widthCons,h.pWidth]
  · rw [fstPair,sndPair,widthCons,h.vWidth]
  · rw [fstPair,widthCons,h.pLength]
  · rw [fstPair,widthCons,h.vLength]
  · intro i hi
    rw [sndPair,sndPair]
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [slotZ,slotZ,slotZ]; exact e
    · rw [slotS,slotS,slotS]
      rw [widthCons] at hi;exact h.slots j (lePred hi)

omit [Model M] in
theorem Tracks.fetch (h : Tracks R l m a) (e : At i a t) :
    At i (G l) (slot i (G l)) ∧ At i (G m) (slot i (G m)) ∧
    R (slot i (G l)) (slot i (G m)) t := by
  refine ⟨⟨?_,rfl⟩,⟨?_,rfl⟩,e.2 ▸ h.slots i e.1⟩
  · rw [inBounds,← h.pWidth,h.pLength];exact e.1
  · rw [inBounds,← h.vWidth,h.vLength];exact e.1

theorem Tracks.reads (h : Tracks R l m a) (e : i <ₚ width a) (k j : M) :
    read l i k = out (slot i (G l)) k ∧ read m i j = out (slot i (G m)) j := by
  unfold Exec.read; rw [h.pLength,h.vLength,small e,small e];exact ⟨rfl,rfl⟩

/-- Literal operation 1 (the variable branch). The witness slot is precisely
    the one computed by the private policy, including clipping. -/
theorem Tracks.pick (h : Tracks R l m a) (d g root x k y j b i : M)
    (e : Exec.pick i l <ₚ width a) :
    Rule d g root x k y j 1 (pairN (ticket b 0 i) l) (pairN b m)
      (out (slot (Exec.pick i l) (G l)) k) (out (slot (Exec.pick i l) (G m)) j)
      (bodyDigit (ticket b 0 i) l) ∧
    R (slot (Exec.pick i l) (G l)) (slot (Exec.pick i l) (G m)) (slot (Exec.pick i l) a) := by
  refine ⟨?_,h.slots _ e⟩
  have r := buildRule d g root x k y j (ticket b 0 i) l b m
  rw [pickChoice _ _ _ _ _ _ _ h.agree] at r
  have v : ticketBuild d x k (ticket b 0 i) l = read l (Exec.pick i l) k := by
    simp only [ticketBuild,ticket,fstPair,sndPair,lit,condZ]
  rw [v,(h.reads e k j).1,(h.reads e k j).2] at r
  exact r

def three (r : PR 3) (x y z : PR k) : PR k := .comp r (push x (push y (push z Fin.elim0)))

theorem threeE (r : PR 3) (x y z : PR k) (s : Fin k → M) :
    eval (three r x y z) s = at3 r (eval x s) (eval y s) (eval z s) := by
  unfold three at3
  rw [Equations.comp];congr 1;funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) k) j
  all_goals simp only [push,Fin.cases_zero,Fin.cases_succ]

def access (i w : PR k) := Code.hd (Code.two (Code.iterate Code.tails) i w)

theorem accessE (i w : PR k) (s : Fin k → M) :
    eval (access i w) s = slot (eval i s) (eval w s) := by
  rw [access,headE,twoE];rfl

def oneRow (r : PR 3) : PR 2 :=
  let i : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  three r (access i (Code.one Code.first s))
    (access i (Code.one Code.first (Code.one Code.second s)))
    (access i (Code.one Code.second (Code.one Code.second s)))

theorem oneRowE (r : PR 3) (i u v w : M) :
    at2 (oneRow r) i (pairN u (pairN v w)) = at3 r (slot i u) (slot i v) (slot i w) := by
  unfold at2 oneRow
  simp only [threeE,accessE,pra_eval]

def checked (r : PR 3) : PR 3 :=
  let u := Code.one Code.second (.proj 0 : PR 3)
  let v := Code.one Code.second (.proj 1 : PR 3)
  let a : PR 3 := .proj 2
  let n := Code.one Code.first (.proj 0 : PR 3)
  let m := Code.one Code.first (.proj 1 : PR 3)
  let w := Code.one widthCode a
  let ok := Code.two (every (oneRow r)) w (Code.pair u (Code.pair v a))
  Code.eqIf n (Code.one widthCode u) (Code.eqIf m (Code.one widthCode v)
    (Code.eqIf n w (Code.eqIf m w ok .zero) .zero) .zero) .zero

theorem guardIff {x y a : M} : eqv x y a Z = O ↔ x = y ∧ a = O := by
  by_cases e : x = y
  · rw [eqvHit _ _ e]; exact ⟨fun h => ⟨e,h⟩,And.right⟩
  · rw [eqvMiss _ _ e];exact iff_of_false (fun h => Equations.nz _ h.symm) (fun h => e h.1)

theorem checkedIff {r : PR 3} :
    at3 (checked r) l m a = O ↔ Tracks (fun x y z => at3 r x y z = O) l m a := by
  unfold at3 checked
  simp only [eqvE,pra_eval,push,Fin.cases_zero,guardIff,everyIff,oneRowE]
  constructor
  · rintro ⟨h,k,p,q,u⟩;exact ⟨h,k,p,q,u⟩
  · intro h;exact ⟨h.pWidth,h.vWidth,h.pLength,h.vLength,h.slots⟩

#print axioms Tracks.pick
#print axioms checkedIff
end Aperture.PRA.Pool
