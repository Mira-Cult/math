import FiniteOrderAnalysis.Internal.AperturePackedTableRepresent
import FiniteOrderAnalysis.Internal.ApertureDiagramPathExt

/-! A single iteration trace of the new top sort stores all stages,
including nonstandard stages. No enumeration of syntax is involved. -/
namespace Aperture.Names.Mixed.PackedTables
open Z3Source Z3Source.Diagram
variable {n : Nat} {M : Henkin (n+3)} {Y : Type} {a : Y → Assign.Map}
  {C D : Slots (n+3)} {x : NumTm} {G : Vector n}

abbrev last (n : Nat) : Keys (n+3) := Fin.last (n+1)
abbrev codeTy (n : Nat) := SortTy.set (top n)

theorem room (n : Nat) : (top n).level+1 < n+3 := by rw [topLevel]; omega

def Family (M : Henkin (n+3)) (P : Nat → Relation n) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {r : Y → Nat} {G : Y → Vector n} {x : Y → NumTm},
    Rich a → Atom a (codeTy n) r → Fields a (sorts n) G → Atom a .nat x →
      Form M a (fun y => P (r y) (G y) (x y))

theorem hasHold (M : Henkin (n+3)) : Family M (Hold M) := by
  intro Y a r G x p z h v
  refine Form.some (s := top n) (Nat.lt_of_succ_lt (room n))
    (F := fun c y => Packed M n (G y) c ∧ Fiber M (top n) (r y) c (x y)) ?_
  exact Form.conj (shownPacked (by omega) (G := fun y => G y.2)
    (h.pull (j := Prod.snd) (Lift.next _ _)) (.fresh _ _)) (Form.fiber M (room _) z.old (.fresh _ _) v.old)

variable {P : Nat → Relation n}

theorem regularAt (v : Family M P) (r : Nat) : Regular M (P r) :=
  fun p h t => v p (p (codeTy n) r) h t

theorem showGraph (v : Family M P) {r c : Y → Nat} {x : Y → NumTm}
    (p : Rich a) (h : Atom a (codeTy n) r) (t : Atom a (top n) c) (u : Atom a .nat x) :
    Form M a (fun y => Graph M (P (r y)) (c y) (x y)) := by
  have q := Form.allVec (sorts n) (admissible (k := n+3) (by omega)) (M := M) (a := a)
    (F := fun G y => ¬(Packed M n G (c y) ∧ P (r y) G (x y))) (by
      intro Z b j l f w
      exact (Form.conj (shownPacked (by omega) w (l t)) (v (l.rich p) (l h) w (l u))).neg)
  exact q.neg.iffOf fun _ => Classical.not_forall_not

theorem showDefines (v : Family M P) {r s : Y → Nat}
    (p : Rich a) (h : Atom a (codeTy n) r) (t : Atom a (codeTy n) s) :
    Form M a (fun y => Defines M (P (r y)) (s y)) := by
  have z := Nat.lt_of_succ_lt (room n)
  refine Form.every (s := top n) z (F := fun u y =>
    Member M (top n) u (s y) ↔ ∃ c x, Tag M (top n) c x u ∧ Graph M (P (r y)) c x) ?_
  refine Form.iff (Form.mem M (room n) (.fresh _ _) t.old) ?_
  refine Form.some (s := top n) (a := ext (top n) a) z (F := fun c y =>
    ∃ x, Tag M (top n) c x y.1 ∧ Graph M (P (r y.2)) c x) ?_
  refine Form.some (s := .nat) (a := ext (top n) (ext (top n) a))
    (by change 0 < n+3; omega) (F := fun x y =>
      Tag M (top n) y.1 x y.2.1 ∧ Graph M (P (r y.2.2)) y.1 x) ?_
  exact Form.conj (Form.tag M z (.old (.fresh _ _)) (.fresh _ _) (.old (.old (.fresh _ _))))
    (showGraph v (((p.next _).next _).next _) h.old.old.old (.old (.fresh _ _)) (.fresh _ _))

def Evolve (M : Henkin (n+3)) (P : Nat → Relation n) : Step (n+3) :=
  fun _ A B => Defines M (P (A (last n))) (B (last n)) ∧
    ∀ i : Fin (n+1), Same M (.set (sorts n i)) (B i.castSucc) 0

theorem evolves (v : Family M P) : Rule M (Evolve M P) := by
  intro Y a x A B p _ u w
  refine Form.conj (showDefines v p (u (last n)) (w (last n))) ?_
  exact Form.finite (F := fun i y => Same M (.set (sorts n i)) (B y i.castSucc) 0)
    (fun i => Form.eq M (admissible (by omega) i) (w i.castSucc) (p _ _))

theorem advanceColumn (v : Family M P) (x : NumTm) (A : Slots (n+3)) :
    ∃ B, Evolve M P x A B := by
  obtain ⟨c,w⟩ := existsDefines (by omega) (regularAt v (A (last n)))
  let B : Slots (n+3) := fun i => if i=last n then c else 0
  refine ⟨B,?_,?_⟩
  · simpa only [B,ite_true] using w
  · intro i
    have e : i.castSucc ≠ last n := by
      intro h
      have a := congrArg Fin.val h
      simp [last] at a
      omega
    simp only [B,ite_eq_right e]
    exact Same.refl (admissible (by omega) i) _

theorem determined (v : Family M P) : Determinate M (Evolve M P) := by
  intro x A B C D h p q
  have e := Rule.change (evolves v) h (fun j => Same.refl (fits j) _) p
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact sameSets M (room n) _ _ (fun t => (e.1 t).trans (q.1 t).symm)
  · have g := admissible (k := n+3) (by omega) j
    exact Same.trans g (e.2 j) (Same.symm g (q.2 j))

end Aperture.Names.Mixed.PackedTables
