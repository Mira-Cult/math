import Init

/-!
# Propositional derivation construction

A small interface for the shared classical Hilbert fragment of distinct
object calculi. The input formulas, derivability predicate and four proof
constructors are supplied by the caller; there is no new formula datatype,
semantic assumption, or object-level axiom. The lemmas below are the existing
propositional proof patterns extracted from PALogic.PAControls.
-/
set_option autoImplicit false

universe u
namespace LogicCommon

/-- The common propositional fragment. This is an explicit parameter, not a
    global instance, so multiple calculi over the same formula type can coexist. -/
structure Hilbert (F : Type u) where
  derives : F → Prop
  imp : F → F → F
  neg : F → F
  mp : ∀ {p q : F}, derives (imp p q) → derives p → derives q
  k1 : ∀ p q : F, derives (imp p (imp q p))
  k2 : ∀ p q r : F, derives (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  k3 : ∀ p q : F, derives (imp (imp (neg q) (neg p)) (imp p q))

namespace Hilbert
variable {F : Type u} (H : Hilbert F)

/-- The exact propositional abbreviations used in PA and L2. -/
abbrev or (p q : F) : F := H.imp (H.neg p) q
abbrev and (p q : F) : F := H.neg (H.imp p (H.neg q))
abbrev iff (p q : F) : F := H.and (H.imp p q) (H.imp q p)

theorem imp_id (p : F) : H.derives (H.imp p p) :=
  H.mp (H.mp (H.k2 p (H.imp p p) p) (H.k1 p (H.imp p p))) (H.k1 p p)

theorem imp_syl {p q r : F} (hpq : H.derives (H.imp p q)) (hqr : H.derives (H.imp q r)) :
    H.derives (H.imp p r) :=
  H.mp (H.mp (H.k2 p q r) (H.mp (H.k1 (H.imp q r) p) hqr)) hpq

theorem imp_mp_ctx {g p q : F} (hpq : H.derives (H.imp g (H.imp p q))) (hp : H.derives (H.imp g p)) :
    H.derives (H.imp g q) :=
  H.mp (H.mp (H.k2 g p q) hpq) hp

theorem imp_swap {p q r : F} (h : H.derives (H.imp p (H.imp q r))) :
    H.derives (H.imp q (H.imp p r)) :=
  H.imp_syl (H.k1 q p) (H.mp (H.k2 p q r) h)

theorem ex_falso (p q : F) : H.derives (H.imp (H.neg p) (H.imp p q)) :=
  H.imp_syl (H.k1 (H.neg p) (H.neg q)) (H.k3 p q)

theorem dne (p : F) : H.derives (H.imp (H.neg (H.neg p)) p) :=
  have h1 := H.imp_syl (H.ex_falso (H.neg p) (H.neg (H.neg (H.neg p)))) (H.k3 (H.neg (H.neg p)) p)
  H.imp_mp_ctx h1 (H.imp_id (H.neg (H.neg p)))

theorem dni (p : F) : H.derives (H.imp p (H.neg (H.neg p))) :=
  H.mp (H.k3 p (H.neg (H.neg p))) (H.dne (H.neg p))

theorem contrapos {p q : F} (h : H.derives (H.imp p q)) :
    H.derives (H.imp (H.neg q) (H.neg p)) :=
  H.mp (H.k3 (H.neg q) (H.neg p)) (H.imp_syl (H.dne p) (H.imp_syl h (H.dni q)))

theorem clavius (r : F) : H.derives (H.imp (H.imp (H.neg r) r) r) :=
  have s1 := H.mp (H.k2 (H.neg r) r (H.neg (H.imp (H.neg r) r)))
               (H.ex_falso r (H.neg (H.imp (H.neg r) r)))
  have s2 := H.imp_syl s1 (H.k3 (H.imp (H.neg r) r) r)
  H.imp_mp_ctx s2 (H.imp_id (H.imp (H.neg r) r))

theorem and_intro {p q : F} (hp : H.derives p) (hq : H.derives q) :
    H.derives (H.and p q) := by
  have h1 : H.derives (H.imp (H.imp p (H.neg q)) (H.neg q)) :=
    H.mp (H.imp_swap (H.imp_id (H.imp p (H.neg q)))) hp
  exact H.mp (H.contrapos h1) (H.mp (H.dni q) hq)

theorem and_left (p q : F) : H.derives (H.imp (H.and p q) p) :=
  H.mp (H.k3 (H.and p q) p) (H.imp_syl (H.ex_falso p (H.neg q)) (H.dni (H.imp p (H.neg q))))

theorem and_right (p q : F) : H.derives (H.imp (H.and p q) q) :=
  H.mp (H.k3 (H.and p q) q) (H.imp_syl (H.k1 (H.neg q) p) (H.dni (H.imp p (H.neg q))))

theorem iff_mp {p q : F} (h : H.derives (H.iff p q)) : H.derives (H.imp p q) :=
  H.mp (H.and_left _ _) h

theorem iff_mpr {p q : F} (h : H.derives (H.iff p q)) : H.derives (H.imp q p) :=
  H.mp (H.and_right _ _) h

theorem or_inl_imp (p q : F) : H.derives (H.imp p (H.or p q)) :=
  H.imp_swap (H.ex_falso p q)

theorem or_inr_imp (p q : F) : H.derives (H.imp q (H.or p q)) :=
  H.k1 q (H.neg p)

theorem or_inl {p q : F} (hp : H.derives p) : H.derives (H.or p q) :=
  H.mp (H.or_inl_imp p q) hp

theorem or_inr {p q : F} (hq : H.derives q) : H.derives (H.or p q) :=
  H.mp (H.or_inr_imp p q) hq

theorem or_elim {p q r : F} (hp : H.derives (H.imp p r)) (hq : H.derives (H.imp q r)) :
    H.derives (H.imp (H.or p q) r) := by
  let disj := H.or p q
  have h_npr : H.derives (H.imp (H.neg r) (H.neg p)) := H.contrapos hp
  have hA : H.derives (H.imp disj (H.imp (H.neg r) q)) :=
    H.imp_swap (H.imp_syl h_npr (H.imp_swap (H.imp_id disj)))
  have hq_lift : H.derives (H.imp (H.imp (H.neg r) q) (H.imp (H.neg r) r)) :=
    H.mp (H.k2 (H.neg r) q r) (H.mp (H.k1 (H.imp q r) (H.neg r)) hq)
  exact H.imp_syl (H.imp_syl hA hq_lift) (H.clavius r)

end Hilbert
end LogicCommon
