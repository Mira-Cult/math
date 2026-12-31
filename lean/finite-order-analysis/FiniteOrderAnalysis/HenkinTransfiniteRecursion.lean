import FiniteOrderAnalysis.HenkinDefinableOrders
import FiniteOrderAnalysis.HenkinSetRecursion
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinTransfiniteRecursion
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
noncomputable section
variable {B : Base}

open FiniteOrderAnalysis.HenkinSetRecursion

structure Recurrence (B : Base) where
  lt : Q B→Q B→Prop
  visible : BinaryVisible B lt
  wf : NoBad B lt
  trans : ∀ a b c, lt a b→lt b c→lt a c
  irrefl : ∀ a, ¬ lt a a
  total : ∀ a b, lt a b ∨ a=b ∨ lt b a
  rule : Nat→Q B→Q B→Prop
  ruleVisible : RowVisible B rule
  localRule : ∀ G H i, (∀ j,lt j i→∀ x,VGraph B G j x ↔ VGraph B H j x) →
    ∀ x,rule G i x ↔ rule H i x

namespace Recurrence
variable (R : Recurrence B)

def on (G : Nat) (i : Q B) : Prop :=
  ∀ j, R.lt j i ∨ j=i → ∀ x,VGraph B G j x ↔ R.rule G j x

theorem onSeen {Y : Type} {a : Y→Assign.Map} {G : Y→Nat} {i : Y→Q B}
    (h : Rich a) (g : Atom a .real G) (t : Term a i) :
    Form B.table a (fun y=>R.on (G y) (i y)) := by
  apply allQ
  let j := Term.here B a
  let h' := h.next .nat
  apply Form.arr (Form.disj (R.visible h' j t.old) (same j t.old))
  apply allQ
  let x := Term.here B (ext .nat a)
  have p := graphSeen g.old.old j.old x
  have q := R.ruleVisible (h'.next .nat) g.old.old j.old x
  exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

def good (i : Q B) := ∃ G,R.on G i

theorem goodVisible : UnaryVisible B R.good := by
  intro Y a i h t
  exact Form.some (s:=.real) (F:=fun G y=>R.on G (i y)) B.enough
    (R.onSeen (h.next .real) (Atom.fresh .real a) t.old)

theorem onPast {G i j} (h : R.on G i) (hj : R.lt j i ∨ j=i) : R.on G j := by
  intro k hk
  apply h k
  rcases hj with hj|rfl
  · rcases hk with hk|rfl
    · exact .inl (R.trans _ _ _ hk hj)
    · exact .inl hj
  · exact hk

theorem agreement {G H i j} (hg : R.on G i) (hh : R.on H j)
    {k : Q B} (ki : R.lt k i ∨ k=i) (kj : R.lt k j ∨ k=j) :
    ∀ x,VGraph B G k x ↔ VGraph B H k x := by
  let P (a : Q B) := (R.lt a i ∨ a=i) ∧ (R.lt a j ∨ a=j) ∧
     ∃ x, ¬ (VGraph B G a x ↔ VGraph B H a x)
  have pv : UnaryVisible B P := by
    intro Y env a hr ta
    apply Form.conj (Form.disj (R.visible hr ta (Term.fixed hr i)) (same ta (Term.fixed hr i)))
    apply Form.conj (Form.disj (R.visible hr ta (Term.fixed hr j)) (same ta (Term.fixed hr j)))
    apply someQ
    let x := Term.here B env
    let g := (hr.next .nat) .real G
    let h := (hr.next .nat) .real H
    have p:=graphSeen g ta.old x
    have q:=graphSeen h ta.old x
    exact ((Form.conj (Form.arr p q) (Form.arr q p)).iffOf
      (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)).neg
  intro x
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ha,min⟩ := minimal R.wf pv (show ∃ a,P a from ⟨k,ki,kj,x,bad⟩)
  obtain ⟨y,hy⟩ := ha.2.2
  apply hy
  rw [hg a ha.1 y,hh a ha.2.1 y]
  apply R.localRule
  intro b hb z
  apply Classical.byContradiction
  intro bz
  have bi : R.lt b i ∨ b=i := .inl (ha.1.elim (fun h=>R.trans _ _ _ hb h) (fun e=>e ▸ hb))
  have bj : R.lt b j ∨ b=j := .inl (ha.2.1.elim (fun h=>R.trans _ _ _ hb h) (fun e=>e ▸ hb))
  exact min b ⟨bi,bj,z,bz⟩ hb

theorem goodTotal : ∀ i,R.good i := by
  intro i
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ha,min⟩ := minimal (P:=fun j=>¬R.good j) R.wf (fun h t=>(R.goodVisible h t).neg) ⟨i,bad⟩
  have prior (b : Q B) (hb : R.lt b a) : R.good b := Classical.byContradiction (fun h=>min b h hb)
  let V (j x : Q B) := R.lt j a ∧ ∃ H,R.on H j ∧ VGraph B H j x
  have vis : BinaryVisible B V := by
    intro Y env j x hr tj tx
    apply Form.conj (R.visible hr tj (Term.fixed hr a))
    exact Form.some (s:=.real) (F:=fun H y=>R.on H (j y) ∧ VGraph B H (j y) (x y)) B.enough
      (Form.conj (R.onSeen (hr.next .real) (Atom.fresh .real env) tj.old)
        (graphSeen (Atom.fresh .real env) tj.old tx.old))
  obtain ⟨G,hG⟩ := buildGraph vis
  have old (j : Q B) (hj : R.lt j a) {H : Nat} (hh : R.on H j) (x : Q B) :
      VGraph B G j x ↔ VGraph B H j x := by
    rw [hG]
    constructor
    · rintro ⟨_,K,hK,hx⟩
      exact (R.agreement hK hh (.inr rfl) (.inr rfl) x).mp hx
    · intro hx
      exact ⟨hj,H,hh,hx⟩
  have pastRule (j : Q B) (hj : R.lt j a) (x : Q B) :
      VGraph B G j x ↔ R.rule G j x := by
    obtain ⟨H,hh⟩ := prior j hj
    apply (old j hj hh x).trans
    apply (hh j (.inr rfl) x).trans
    apply R.localRule
    intro b hb z
    obtain ⟨K,hK⟩ := prior b (R.trans _ _ _ hb hj)
    exact (R.agreement hh hK (.inl hb) (.inr rfl) z).trans (old b (R.trans _ _ _ hb hj) hK z).symm
  let W (j x : Q B) := (R.lt j a ∧ VGraph B G j x) ∨ (j=a ∧ R.rule G a x)
  have wvis : BinaryVisible B W := by
    intro Y env j x hr tj tx
    exact Form.disj (Form.conj (R.visible hr tj (Term.fixed hr a)) (graphSeen (hr .real G) tj tx))
      (Form.conj (same tj (Term.fixed hr a)) (R.ruleVisible hr (hr .real G) (Term.fixed hr a) tx))
  obtain ⟨L,hL⟩ := buildGraph wvis
  have samePast (j : Q B) (hj : R.lt j a) (x : Q B) :
      VGraph B G j x ↔ VGraph B L j x := by
    rw [hL]
    constructor
    · exact fun hx=>.inl ⟨hj,hx⟩
    · rintro (⟨_,hx⟩|⟨e,_⟩)
      · exact hx
      · exact (R.irrefl a (e ▸ hj)).elim
  apply ha
  refine ⟨L,?_⟩
  intro j hj x
  rcases hj with hj|e
  · exact (samePast j hj x).symm.trans ((pastRule j hj x).trans
      (R.localRule G L j (fun b hb=>samePast b (R.trans _ _ _ hb hj)) x))
  · subst j
    have e : VGraph B L a x ↔ R.rule G a x := by
      rw [hL]
      constructor
      · rintro (⟨h,_⟩|⟨_,h⟩)
        · exact (R.irrefl a h).elim
        · exact h
      · exact fun h=>.inr ⟨rfl,h⟩
    exact e.trans (R.localRule G L a samePast x)

theorem setRecursion : ∃ G,∀ i x,VGraph B G i x ↔ R.rule G i x := by
  let V (i x : Q B) := ∃ H,R.on H i ∧ VGraph B H i x
  have v : BinaryVisible B V := by
    intro Y env i x hr ti tx
    exact Form.some (s:=.real) (F:=fun H y=>R.on H (i y) ∧ VGraph B H (i y) (x y)) B.enough
      (Form.conj (R.onSeen (hr.next .real) (Atom.fresh .real env) ti.old)
        (graphSeen (Atom.fresh .real env) ti.old tx.old))
  obtain ⟨G,hG⟩ := buildGraph v
  refine ⟨G,?_⟩
  intro i x
  obtain ⟨H,hH⟩ := R.goodTotal i
  have agree (j : Q B) (hj : R.lt j i ∨ j=i) (z : Q B) :
      VGraph B G j z ↔ VGraph B H j z := by
    rw [hG]
    constructor
    · rintro ⟨K,hK,hz⟩
      exact (R.agreement hK hH (.inr rfl) hj z).mp hz
    · intro hz
      exact ⟨H,R.onPast hH hj,hz⟩
  exact (agree i (.inr rfl) x).trans ((hH i (.inr rfl) x).trans
    (R.localRule H G i (fun j hj z=>(agree j (.inl hj) z).symm) x))

#print axioms agreement
#print axioms goodTotal
#print axioms setRecursion
end Recurrence
end
end FiniteOrderAnalysis.HenkinTransfiniteRecursion

