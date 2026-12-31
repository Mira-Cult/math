import OrdinalAnalysisExamples.RelativeSearch
import Mathlib.Computability.Primrec.List

/-! Numerical oracle primitive recursion: only total primitive recursors, not
unbounded search. Function arguments and outputs use fixed natural-number
codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch

/-- The least closure of numerical PR maps and specified total oracle maps
under composition, pairing and primitive recursion. -/
inductive PrimrecIn (O : Set (Nat → Nat)) : (Nat → Nat) → Prop
  | prim {f} : Primrec f → PrimrecIn O f
  | oracle {f} : f ∈ O → PrimrecIn O f
  | comp {f g} : PrimrecIn O f → PrimrecIn O g →
      PrimrecIn O (fun n => f (g n))
  | pair {f g} : PrimrecIn O f → PrimrecIn O g →
      PrimrecIn O (fun n => Nat.pair (f n) (g n))
  | prec {f g} : PrimrecIn O f → PrimrecIn O g →
      PrimrecIn O (fun p => (Nat.unpair p).2.rec (f (Nat.unpair p).1)
        (fun n a => g (Nat.pair (Nat.unpair p).1 (Nat.pair n a))))

namespace PrimrecIn
variable {O : Set (Nat → Nat)}
theorem ofEq {f g : Nat → Nat} (h : PrimrecIn O f) (eq : ∀ n, f n = g n) :
    PrimrecIn O g := by
  have e : f = g := funext eq
  rwa [← e]

theorem binary {f g : Nat → Nat} {b : Nat → Nat → Nat}
    (hb : Primrec₂ b) (hf : PrimrecIn O f) (hg : PrimrecIn O g) :
    PrimrecIn O (fun n => b (f n) (g n)) := by
  have hp : Primrec (fun p => b (Nat.unpair p).1 (Nat.unpair p).2) :=
    hb.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact ofEq (.comp (.prim hp) (.pair hf hg)) (by intro n; simp)

/-- Parameterized bounded iteration, with a separate relative PR bound. -/
theorem iterate {f g l : Nat → Nat} (hf : PrimrecIn O f)
    (hg : PrimrecIn O g) (hl : PrimrecIn O l) :
    PrimrecIn O (fun p => (l p).rec (f p) (fun n a => g (Nat.pair p (Nat.pair n a)))) := by
  exact ofEq (.comp (.prec hf hg) (.pair (.prim Primrec.id) hl)) (by intro n; simp)

/-- If every oracle generator is itself primitive recursive, the closure
is ordinary Mathlib primitive recursion. In particular no minimization is
hidden in any of these conversions. -/
theorem ordinary (hO : ∀ f ∈ O, Primrec f) {f : Nat → Nat}
    (hf : PrimrecIn O f) : Primrec f := by
  induction hf with
  | prim hp => exact hp
  | oracle h => exact hO _ h
  | comp _ _ ihf ihg => exact ihf.comp ihg
  | pair _ _ ihf ihg => exact Primrec₂.natPair.comp ihf ihg
  | @prec f g hf hg ihf ihg =>
    exact Primrec.nat_rec' (Primrec.snd.comp Primrec.unpair)
      (ihf.comp (Primrec.fst.comp Primrec.unpair))
      ((ihg.comp (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂)

/-- This restricted closure is contained in actual Mathlib oracle computation,
relative to any oracle set that realizes the generators. -/
theorem realized {Q : Oracle} (hO : ∀ f ∈ O, TotalIn Q f)
    {f : Nat → Nat} (hf : PrimrecIn O f) : TotalIn Q f := by
  induction hf with
  | prim hp => exact RelativeSearch.prim hp
  | oracle h => exact hO _ h
  | comp _ _ ihf ihg => exact RelativeSearch.comp ihf ihg
  | pair _ _ ihf ihg => exact RelativeSearch.pair ihf ihg
  | @prec f g hf hg ihf ihg =>
    apply Nat.RecursiveIn.of_eq (.prec ihf ihg)
    intro p
    change (let (a,n) := Nat.unpair p; n.rec (Part.some (f a)) (fun k ih => ih.bind (fun j => Part.some (g (Nat.pair a (Nat.pair k j)))))) = Part.some ((Nat.unpair p).2.rec (f (Nat.unpair p).1) (fun n a => g (Nat.pair (Nat.unpair p).1 (Nat.pair n a))))
    generalize Nat.unpair p = q
    rcases q with ⟨a,n⟩
    dsimp only
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive := fun _ => Part Nat) (Part.some (f a)) (fun k ih =>
        ih.bind (fun j => Part.some (g (Nat.pair a (Nat.pair k j))))) n).bind
        (fun j => Part.some (g (Nat.pair a (Nat.pair n j)))) = _
      rw [ih,Part.bind_some]

end PrimrecIn
#print axioms PrimrecIn.iterate
#print axioms PrimrecIn.realized
#print axioms PrimrecIn.ordinary
end OrdinalProperties.RelativeSearch
