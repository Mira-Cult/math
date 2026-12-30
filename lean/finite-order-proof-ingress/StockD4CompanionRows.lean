import StockD4CanonicalCheck
import StockModelCompilerTotal

/-! Companion Code201 producer on the genuine historical contextual atlas.
The producer runs on the bounded descending-address / ascending-row table,
with the actual original child keys and prior row only. No PR source-local
constructor is assumed completed by the old Plan compiler. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CompanionRows
open Bridge Code StockSponsor.PRA
open StockModelCompilerAtlas (atlasPR askAt)
open StockModelCompilerAtlasValid (capPR cap_eval)
open StockModelCompilerAtlasBounds (spread mono_rank spread_zero address_fits child_fits)
open StockModelReverseHeap (child order child_earlier original_index)
open StockModelInferTableAt (rows result result_at earlier at_three)
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRTable (priorPR)
open StockModelCompilerTotal (reverseIndex restore)
open StockModelSourceGrammar (Parsed)
open StockD4CanonicalCheck (codeOk)
open StockActualTable (prior_model)
open StockD4CodeHeader (plan planPR plan_eval)
open StockSponsor.Static (Occurrence)
variable {M : Type} [Ops M] [Model M]

def rawKey {k : Nat} (i r : PR k) : PR k :=
  two atlasPR (two reverseIndex r i) r
def key (r i : M) : M := at2 atlasPR (StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) ⊖ₚ S i) r

theorem key_eval {k : Nat} (i r : PR k) (v : Fin k → M) :
    eval (rawKey i r) v = key (eval r v) (eval i v) := by
  have reverse (r i : M) : at2 reverseIndex r i = StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) ⊖ₚ S i := by
    let a := push r (push i Fin.elim0)
    have a0 : a 0 = r := rfl
    have a1 : a 1 = i := rfl
    change eval reverseIndex a = _
    unfold reverseIndex
    rw [subE,oneE,incE,Equations.proj,a0,Equations.proj,a1,cap_eval]
  rw [rawKey,twoE,twoE,reverse]
  rfl

def childOffset (a : Nat) : PR 3 :=
  let r := PR.proj 2
  let j := two reverseIndex r (.proj 0)
  sub (one capPR r) (inc (add (add j j) (constant a)))
def readChild (a : Nat) : PR 3 :=
  let k := rawKey (.proj 0) (.proj 2)
  chooseZero (two askAt (one pred k) (constant a)) .zero
    (priorPR (.proj 0) (childOffset a) (.proj 1))

def buildRows (build : PR 3) : PR 3 :=
  let k := rawKey (.proj 0) (.proj 2)
  chooseZero k .zero (three build (one pred k) (readChild 0) (readChild 1))

def wanted (term : PR 2) (w c : M) : Prop :=
  at2 (codeOk term) c (at1 Occurrence.target.out.pr w) = O ∧
    plan c = at1 StockSponsor.Static.planPR w
def previous (term : PR 2) (w a v : M) : Prop :=
  let p := at2 askAt w a
  (p = Z → v = Z) ∧ (p ≠ Z → wanted term (P p) v)

structure Local (valid : PR 1) (term : PR 2) (build : PR 3) : Prop where
  down : ∀ w x a : M, Parsed .proof (Aperture.PRA.F w) → at1 valid w = O →
    (a = Z ∨ a = O) → at2 askAt w a = S x → at1 valid x = O
  assemble : ∀ w l r : M, Parsed .proof (Aperture.PRA.F w) → at1 valid w = O →
    previous term w Z l → previous term w O r → wanted term w (at3 build w l r)

theorem child_offset (a : Nat) (r i t : M) :
    at3 (childOffset a) i t r =
      order (StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r)) (child (StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) ⊖ₚ S i) (lit a)) := by
  let v := push i (push t (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v2 : v 2 = r := rfl
  change eval (childOffset a) v = _
  unfold childOffset
  rw [subE,oneE,incE,addE,addE,twoE,Equations.proj,v2,Equations.proj,v0,
    constE,cap_eval]
  let x := push r (push i Fin.elim0)
  have x0 : x 0 = r := rfl
  have x1 : x 1 = i := rfl
  have q : at2 reverseIndex r i = StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) ⊖ₚ S i := by
    change eval reverseIndex x = _
    unfold reverseIndex
    rw [subE,oneE,incE,Equations.proj,x0,Equations.proj,x1,cap_eval]
  rw [q]
  rfl

theorem child_read (build : PR 3) (r i : M) (a : Nat) :
    let j := StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) ⊖ₚ S i
    at3 (readChild a) i (rows (buildRows build) r i) r =
      cond (at2 askAt (P (key r i)) (lit a)) Z
        (valAtM (i ⊖ₚ S (order (StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r)) (child j (lit a)))) (rows (buildRows build) r i)) := by
  let t := rows (buildRows build) r i
  let v := push i (push t (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = t := rfl
  have v2 : v 2 = r := rfl
  change eval (readChild a) v = _
  unfold readChild
  rw [chooseE,twoE,oneE,key_eval,Equations.proj,Equations.proj,v0,v2,predE,constE,Equations.zero,prior_model,
    Equations.proj,v0,Equations.proj,v1]
  change cond _ Z (valAtM (i ⊖ₚ S (at3 (childOffset a) i t r)) t) = _
  rw [child_offset]

theorem build_row (build : PR 3) (r i : M) (live : key r i ≠ Z) :
    let t := rows (buildRows build) r i
    result (buildRows build) r i =
      at3 build (P (key r i)) (at3 (readChild 0) i t r) (at3 (readChild 1) i t r) := by
  dsimp only
  rw [result_at]
  let t := rows (buildRows build) r i
  let v := push i (push t (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v2 : v 2 = r := rfl
  change eval (buildRows build) v = _
  unfold buildRows
  rw [chooseE,key_eval,Equations.proj,Equations.proj,v0,v2,condNZ live,at_three,oneE,predE,
    key_eval,Equations.proj,Equations.proj,v0,v2]
  rfl

def score (valid : PR 1) (term : PR 2) : PR 3 :=
  let k := rawKey (.proj 0) (.proj 2)
  let w := one pred k
  let c := PR.proj 1
  let good := pAnd (two (codeOk term) c (one Occurrence.target.out.pr w))
    (pEq (one StockD4CodeHeader.planPR c) (one StockSponsor.Static.planPR w))
  chooseZero k .zero
    (eqIf (one valid w) (inc .zero) (eqIf good (inc .zero) .zero (inc .zero)) .zero)

theorem score_exact (valid : PR 1) (term : PR 2) (r i c : M) :
    at3 (score valid term) i c r = Z ↔ (key r i ≠ Z → at1 valid (P (key r i)) = O → wanted term (P (key r i)) c) := by
  let v := push i (push c (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = r := rfl
  change eval (score valid term) v = Z ↔ _
  unfold score
  rw [chooseE,key_eval,Equations.proj,Equations.proj,v0,v2,Equations.zero]
  by_cases h : key r i = Z
  · rw [h,condZ]
    exact ⟨fun _ q _ => False.elim (q rfl),fun _ => rfl⟩
  · rw [condNZ h]
    have hv : eval (one valid (one pred (rawKey (.proj 0) (.proj 2)))) v = at1 valid (P (key r i)) := by
      rw [oneE,oneE,predE,key_eval,Equations.proj,Equations.proj,v0,v2]
    have hv1 : eval (inc (.zero : PR 3)) v = O := by rw [incE,Equations.zero]; rfl
    by_cases hb : at1 valid (P (key r i)) = O
    · rw [eqIfSame _ _ _ _ _ (hv.trans (hb.trans hv1.symm))]
      have q : eval (pAnd
      (two (codeOk term) (.proj 1) (one Occurrence.target.out.pr (one pred (rawKey (.proj 0) (.proj 2)))))
      (pEq (one StockD4CodeHeader.planPR (.proj 1))
        (one StockSponsor.Static.planPR (one pred (rawKey (.proj 0) (.proj 2)))))) v = O ↔
        wanted term (P (key r i)) c := by
        simp only [StockD4CodeHeader.and_eval,StockD4CodeHeader.eq_eval,twoE,oneE,predE,
          key_eval,Equations.proj,v0,v1,v2,plan_eval]
        rfl
      by_cases w : wanted term (P (key r i)) c
      · rw [eqIfSame _ _ _ _ _ ((q.mpr w).trans hv1.symm),Equations.zero]
        exact ⟨fun _ _ _ => w,fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by intro e; apply w; exact q.mp (e.trans hv1)),hv1]
        exact ⟨fun e => False.elim (oneNeZero e),fun z => False.elim (w (z h hb))⟩
    · rw [eqIfDiff _ _ _ _ _ (by intro e; exact hb (hv.symm.trans (e.trans hv1))),Equations.zero]
      exact ⟨fun _ _ b => False.elim (hb b),fun _ => rfl⟩

theorem all_rows (valid : PR 1) (term : PR 2) (build : PR 3) (localized : Local (M:=M) valid term build)
    (r i : M) (parsed : Parsed .proof (Aperture.PRA.F r)) :
    key r i ≠ Z → at1 valid (P (key r i)) = O → wanted term (P (key r i)) (result (buildRows build) r i) := by
  apply (score_exact valid term r i _).mp
  change StockModelIndexedAudit.localScore (buildRows build) (score valid term) r i = Z
  apply StockModelIndexedAudit.every_row
  intro n prior
  apply (score_exact valid term r n _).mpr
  intro live own
  let K := StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r)
  let j := K ⊖ₚ S n
  let w := key r n
  let t := rows (buildRows build) r n
  change wanted term (P w) (result (buildRows build) r n)
  have posj : j ≠ Z := by
    intro q
    have e : w = Z := by unfold w key; change at2 atlasPR j r = _; rw [q,StockModelCompilerAtlas.at_zero]
    exact live e
  have ord : order K j = n := restore K n posj
  have wf := StockModelCompilerAtlasValid.sound r j parsed live
  have parsedW : Parsed .proof (Aperture.PRA.F (P w)) := wf.1
  have adapter (a : Nat) (arm : (lit a : M) = Z ∨ (lit a : M) = O) :
      previous term (P w) (lit a) (at3 (readChild a) n t r) := by
    let ask := at2 askAt (P w) (lit a)
    constructor
    · intro z
      change ask = Z at z
      rw [child_read]
      change cond ask Z _ = _
      rw [z,condZ]
    · intro z
      change ask ≠ Z at z
      let x := P ask
      let childJ := child j (lit a)
      let lowIx := order K childJ
      have ask_eq : at2 askAt (P w) (lit a) = S x := (pos z).symm
      have edge : at2 atlasPR childJ r = S x := by
        unfold childJ
        rw [StockModelCompilerAtlas.at_child r j (lit a) arm posj]
        change cond w Z (at2 askAt (P w) (lit a)) = _
        rw [condNZ live,ask_eq]
      have low := (StockModelCompilerAtlasValid.catalogue _ parsedW).advance _ x arm ask_eq
      have cap' : spread (Aperture.PRA.F x) (S childJ) ≤ₚ K := child_fits _ _ _ _ _ arm wf.2 low.1
      have fit : S childJ ≤ₚ K := address_fits _ _ _ cap'
      have prev : S lowIx ≤ₚ n := by rw [← ord]; exact child_earlier _ _ _ posj fit
      have h := (score_exact valid term r lowIx _).mp (prior lowIx prev)
      have fixed : key r lowIx = S x := by
        unfold key lowIx
        rw [show StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) = K from rfl,original_index K childJ fit,edge]
      rw [fixed,predS] at h
      have childOwn := localized.down _ _ _ parsedW own arm ask_eq
      have hactual := h (Equations.nz _) childOwn
      have q : at3 (readChild a) n t r = result (buildRows build) r lowIx := by
        rw [child_read]
        change cond ask Z (valAtM (n ⊖ₚ S lowIx) t) = _
        rw [condNZ z]
        exact earlier _ _ _ _ prev
      change wanted term x (at3 (readChild a) n t r)
      rw [q]
      exact hactual
  rw [build_row build r n live]
  exact localized.assemble _ _ _ parsedW own
    (adapter 0 (.inl rfl)) (adapter 1 (.inr rfl))

def runRoot (build : PR 3) : PR 1 :=
  two (StockIndexedUnifiedPRTableAt.appendAt (buildRows build))
    (sub (one capPR (.proj 0)) (constant 2)) (.proj 0)

theorem run_eq (build : PR 3) (r : M) :
    at1 (runRoot build) r = result (buildRows build) r (order (StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r)) O) := by
  let v := push r Fin.elim0
  have v0 : v 0 = r := rfl
  change eval (runRoot build) v = _
  unfold runRoot
  rw [twoE,subE,oneE,Equations.proj,v0,constE,cap_eval]
  rfl

theorem root (valid : PR 1) (term : PR 2) (build : PR 3) (localized : Local (M:=M) valid term build) (r : M)
    (parsed : Parsed .proof (Aperture.PRA.F r)) (own : at1 valid r = O) : wanted term r (at1 (runRoot build) r) := by
  let K := StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r)
  have fit : S (O : M) ≤ₚ K := by
    have h := mono_rank Z (Aperture.PRA.F r) (S (O : M)) (leZ _)
    rw [spread_zero] at h
    exact h
  have e : key r (order K O) = S r := by
    unfold key
    rw [show StockModelCompilerAtlasBounds.cap (Aperture.PRA.F r) = K from rfl,original_index K O fit,StockModelCompilerAtlas.root]
  have q := all_rows valid term build localized r (order K O) parsed
  rw [e,predS] at q
  rw [run_eq]
  exact q (Equations.nz _) own

#print axioms all_rows
#print axioms root

#print axioms child_read
#print axioms score_exact
end Aperture.PRA.StockD4CompanionRows
