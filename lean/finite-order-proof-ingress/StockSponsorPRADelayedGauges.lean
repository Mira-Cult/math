import StockSponsorPRADelayedTableQF

/-!
**Search terms** · gauge grammar | tester stack | child descriptors | column safety
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


variable {D w : M} {P Q : M → Prop}

omit [Model M] in
theorem Terms.safe (h : Terms D P) {t : M} (v : P t) : Numeric.Safe Z (fieldM t 1) :=
  ((h t).mp v).2.1

def gaugeRow (w : M) (P : M → Prop) (p : M) (_ _ r : Prop) :=
  let t := fieldM p 3
  let q := fieldM p 4
  p = gauge w ∨ (r ∧ (((p = layer 1 t q ∨ p = layer 2 t q) ∧ P t) ∨
    (p = hold t q ∧ Numeric.Safe Z t)))

def Gauges (w : M) (P Q : M → Prop) := ∀ p, Q p ↔ p ≠ Z ∧
  gaugeRow w P p (Q (fieldM p 2)) (Q (fieldM p 3)) (Q (fieldM p 4))

theorem gauges (w : M) (hp : QF P) : ∃ Q, QF Q ∧ Gauges w P Q := by
  apply tableQF (gaugeRow w P)
  dsimp only [gaugeRow]
  refine QF.conj (by unfold F; pra_matrix) (.disj (by unfold F; pra_matrix)
    (.conj ?_ (.disj (.conj ?_ (qfAt hp (by unfold F fieldM; pra_matrix))) ?_)))
  · unfold flag valAtM run F G fieldM; pra_matrix
  · unfold layer node4M consN pairN tri fieldM F; pra_matrix
  · unfold hold Numeric.Safe wfEM closedEM node4M consN pairN tri fieldM F; pra_matrix

theorem Gauges.ground (h : Gauges w P Q) : Q (gauge w) :=
  (h _).mpr ⟨Equations.nz _,Or.inl rfl⟩

theorem Gauges.plus (h : Gauges w P Q) {p t : M} (p0 : Q p) (t0 : P t) : Q (layer 1 t p) := by
  apply (h _).mpr
  refine ⟨Equations.nz _,Or.inr ?_⟩
  unfold layer
  rw [fieldM_node4_3,fieldM_node4_4]
  exact ⟨p0,Or.inl ⟨Or.inl rfl,t0⟩⟩

theorem Gauges.times (h : Gauges w P Q) {p t : M} (p0 : Q p) (t0 : P t) : Q (layer 2 t p) := by
  apply (h _).mpr
  refine ⟨Equations.nz _,Or.inr ?_⟩
  unfold layer
  rw [fieldM_node4_3,fieldM_node4_4]
  exact ⟨p0,Or.inl ⟨Or.inr rfl,t0⟩⟩

theorem Gauges.carry (h : Gauges w P Q) {p t : M} (p0 : Q p) (t0 : Numeric.Safe Z t) :
    Q (hold t p) := by
  apply (h _).mpr
  refine ⟨Equations.nz _,Or.inr ?_⟩
  unfold hold
  rw [fieldM_node4_3,fieldM_node4_4]
  exact ⟨p0,Or.inr ⟨rfl,t0⟩⟩

theorem Gauges.clean (h : Gauges w P Q) (t : Terms D P) (hq : QF Q) :
    ∀ p, Q p → top p = w ∧ Clean (col p) := by
  apply strongQF
  · refine QF.imp hq ?_
    unfold top Clean col foldrM fieldM
    pra_matrix
  intro p ih good
  obtain ⟨nz,step⟩ := (h _).mp good
  rcases step with g | ⟨q,r⟩
  · rw [g,top,col,gauge,fieldM_node2_1,fieldM_node2_2]
    exact ⟨rfl,clean_zero⟩
  obtain ⟨head,ok⟩ := ih _ (fieldM_lt_any nz 4) q
  unfold top at head
  rcases r with ⟨g|g,v⟩|⟨g,v⟩
  · rw [g,top,col,layer,fieldM_node4_1,fieldM_node4_2,clean_cons,sndPair]
    exact ⟨head,t.safe v,ok⟩
  · rw [g,top,col,layer,fieldM_node4_1,fieldM_node4_2,clean_cons,sndPair]
    exact ⟨head,t.safe v,ok⟩
  · rw [g,top,col,hold,fieldM_node4_1,fieldM_node4_2,clean_cons,sndPair]
    exact ⟨head,v,ok⟩

#print axioms gauges
#print axioms Gauges.clean
end StockSponsor.PRA.Delayed.Linked
