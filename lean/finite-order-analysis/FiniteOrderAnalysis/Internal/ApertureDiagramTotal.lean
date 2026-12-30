import FiniteOrderAnalysis.Internal.ApertureDiagramRecursion

/-! Every literal represented PR expression has a unique value modulo
the diagram equality, for arbitrary parameter terms, not just numerals. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k n m : Nat} {M : Henkin k} {p : PR n} {b : PR n} {f : PR (n+2)}
  {xs : Terms n} {i y j r z : NumTm}

def Coequal (M : Henkin k) (xs ys : Terms n) := ∀ i, Equal M (xs i) (ys i)

theorem Coequal.cons {xs ys : Terms n} (e : Equal M i j) (h : Coequal M xs ys) :
    Coequal M (terms i xs) (terms j ys) := by
  intro l
  cases l using Fin.cases with
  | zero => exact e
  | succ l => exact h l

theorem Coequal.refl (g : 2 ≤ k) (xs : Terms n) : Coequal M xs xs :=
  fun _ => Equal.refl g _

theorem recZero (g : 2 ≤ k) (b : PR n) (f : PR (n+2)) (xs : Terms n) (y : NumTm) :
    Rec M b f xs .zero y ↔ Graph M b xs y := by
  refine ⟨fun h => ?_,Rec.start g⟩
  rcases Rec.cases g h with a|⟨j,_,e,_⟩
  · exact a.2
  · exact (notZero M g j (Equal.symm g e)).elim

theorem recNext (g : 2 ≤ k) (b : PR n) (f : PR (n+2)) (xs : Terms n) (i y : NumTm) :
    Rec M b f xs i.succ y ↔
    ∃ r, Rec M b f xs i r ∧ Graph M f (terms r (terms i xs)) y := by
  refine ⟨fun h => ?_,fun ⟨_,a,d⟩ => Rec.advance g a d⟩
  rcases Rec.cases g h with a|⟨j,r,e,u,t⟩
  · exact (notZero M g i a.1).elim
  have l := Equal.symm g (Equal.before g e)
  exact ⟨r,Rec.transport g u l (Equal.refl g r),
    Graph.input t g (Coequal.cons (Equal.refl g r) (Coequal.cons l (Coequal.refl g xs)))⟩

def One (M : Henkin k) (p : PR n) (xs : Terms n) :=
  ∃ y, Graph M p xs y ∧ ∀ z, Graph M p xs z → Equal M y z

def Functional (M : Henkin k) (p : PR n) := ∀ xs, One M p xs

theorem Defined.one (M : Henkin k) (g : 2 ≤ k) (b : PR n) (f : PR (n+2)) (xs : Terms n) :
    Unary M (fun i => One M (.recN b f) (terms i xs)) := by
  refine Defined.someN g (F := fun y t =>
    Rec M b f xs (t 0) y ∧ ∀ z, Rec M b f xs (t 0) z → Equal M y z) ?_
  refine Defined.both (Defined.recGraphAt M g b f xs (.var 1) (.var 0)) ?_
  refine Defined.every g (F := fun z t =>
    Rec M b f xs (t 1) z → Equal M (t 0) z) ?_
  exact Defined.arrow (Defined.recGraphAt M g b f xs (.var 2) (.var 0))
    (Defined.eq M g (.var 1) (.var 0))

theorem Functional.recN (g : 2 ≤ k) (a : Functional M b) (c : Functional M f) :
    Functional M (.recN b f) := by
  intro ys
  rw [unfoldTerms ys]
  generalize tail ys = xs
  apply inductionOnTerms g (Defined.one M g b f xs)
  · obtain ⟨y,d,v⟩ := a xs
    exact ⟨y,Rec.start g d,fun z l => v z ((recZero g _ _ _ _).mp l)⟩
  · rintro i ⟨r,u,t⟩
    obtain ⟨y,d,v⟩ := c (terms r (terms i xs))
    refine ⟨y,Rec.advance g u d,fun z h => ?_⟩
    obtain ⟨r',u',t'⟩ := (recNext g _ _ _ _ _).mp h
    exact v z (Graph.input t' g (Coequal.cons (Equal.symm g (t r' u'))
      (Coequal.refl g _)))

-- The finite vector of intermediate witnesses need not be chosen
-- by an object-language choice axiom.
theorem assemble {w : Fin m → NumTm → Prop} (a : ∀ i, ∃ y, w i y) :
    ∃ zs : Terms m, ∀ i, w i (zs i) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m h =>
    obtain ⟨z,l⟩ := a 0
    obtain ⟨zs,t⟩ := h (w := fun i => w i.succ) (fun i => a i.succ)
    refine ⟨terms z zs,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact l
    | succ i => exact t i

theorem Functional.comp (g : 2 ≤ k) {p : PR m} {ps : Fin m → PR n}
    (a : Functional M p) (c : ∀ i, Functional M (ps i)) :
    Functional M (.comp p ps) := by
  intro xs
  obtain ⟨zs,h⟩ := assemble (w := fun i y =>
    Graph M (ps i) xs y ∧ ∀ z, Graph M (ps i) xs z → Equal M y z)
      (fun i => c i xs)
  obtain ⟨y,d,v⟩ := a zs
  refine ⟨y,(compGraph g _ _ _ _).mpr ⟨zs,fun i => (h i).1,d⟩,fun z q => ?_⟩
  obtain ⟨us,t,w⟩ := (compGraph g _ _ _ _).mp q
  exact v z (Graph.input w g fun i => Equal.symm g ((h i).2 _ (t i)))

theorem total (M : Henkin k) (g : 2 ≤ k) (p : PR n) : Functional M p := by
  induction p with
  | zero => exact fun _ => ⟨.zero,Equal.refl g _,fun _ e => Equal.symm g e⟩
  | succ => exact fun xs => ⟨(xs 0).succ,Equal.refl g _,fun _ e => Equal.symm g e⟩
  | proj j => exact fun xs => ⟨xs j,Equal.refl g _,fun _ e => Equal.symm g e⟩
  | comp _ _ a c => exact Functional.comp g a c
  | recN _ _ a c => exact Functional.recN g a c

theorem unique (g : 2 ≤ k) (a : Graph M p xs y) (c : Graph M p xs z) :
    Equal M y z := by
  obtain ⟨_,_,v⟩ := total M g p xs
  exact Equal.trans g (Equal.symm g (v y a)) (v z c)

end Aperture.Names

