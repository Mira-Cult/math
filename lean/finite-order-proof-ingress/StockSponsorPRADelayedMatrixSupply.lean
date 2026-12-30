import StockSponsorPRADelayedMatrixDemand
/-!
**Search terms** · EqSubst | QF invariant | formula demand | de Bruijn depth | formPR
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

def Supply (R : M → M → M → M → Prop) (f v C : M) :=
  tagged f ∧ ∀ s, s <ₚ width f → ∀ i, i <ₚ need f s → R v C s i

def Ready (R : M → M → M → M → Prop) (w : M) := Supply R (F w) (V w) (roof w)

theorem ready_job (f v C : M) : Ready R (job f v C) ↔ Supply R f v C := by
  simp only [Ready,job,V,roof,fstPair,sndPair]

def Test (R : M → M → M → M → Prop) :=
  QF (fun w => R (V (F (F w))) (roof (F (F w))) (G (F w)) (G w))

theorem ready_qf (h : Test R) : QF (Ready R) := by
  refine QF.conj (by unfold tagged coord F; pra_matrix) ?_
  apply boundedQF (p:=fun w s => ∀ i, i <ₚ need (F w) s → R (V w) (roof w) s i)
    (b:=fun w => width (F w))
  · unfold width coord F; pra_matrix
  apply boundedQF (p:=fun w i => R (V (F w)) (roof (F w)) (G w) i)
    (b:=fun w => need (F (F w)) (G w))
  · unfold need coord F G; pra_matrix
  exact h

def IssuedAt (s a H k : M) :=
  Stable a ∧ k <ₚ size H ∧ valAtM k H = sPosM (guard s a)

structure Inventory (R : M → M → M → M → Prop) : Prop where
  test : Test R
  start : ∀ s a b f c d, StockModelSourceGrammar.Parsed .term a →
    StockModelSourceGrammar.Parsed .term b → StockModelSourceGrammar.Parsed .formula f →
    Source 27 (rule s a b f) c d → ∀ t, t <ₚ size (context c s) →
    ∀ i, i <ₚ valAtM t (context c s) →
    R (viewAt (requestAt (rule s a b f) c d))
      (frame s (term a d) (term b d) (initial s a b f c d)) t i
  push : ∀ v C H s i, Keeps C H → R v C s i → R v H s i
  flip : ∀ f v C s i, R v C s i → R (reverse f v C) C s i
  here : ∀ v s a H k, IssuedAt s a H k → R (extend v s a H k) H s Z
  later : ∀ v s a H k t i, IssuedAt s a H k → R v H t i →
    R (extend v s a H k) H t (if s = t then S i else i)

theorem Inventory.seed (h : Inventory R) : Seed (Ready R) := by
  intro s a b f c d pa pb pf src wf
  rw [ready_job]
  obtain ⟨ok,w,ns⟩ := formed _ _ wf
  exact ⟨ok,fun t lt i hi => h.start s a b f c d pa pb pf src t (leTrans lt w)
    i (leTrans hi (ns t lt))⟩

variable {f g s v C H a k : M} {j : Nat}

omit [Model M] in
theorem Inventory.weaken (h : Inventory R) (u : Supply R f v C) (ext : Keeps C H) :
    Supply R f v H :=
  ⟨u.1,fun t lt i hi => h.push _ _ _ _ _ ext (u.2 t lt i hi)⟩

omit [Model M] in
theorem Inventory.turn (h : Inventory R) (g : M) (u : Supply R f v C) (ext : Keeps C H) :
    Supply R f (reverse g v C) H :=
  h.weaken ⟨u.1,fun t lt i hi => h.flip _ _ _ _ _ (u.2 t lt i hi)⟩ ext

theorem binary (hj : j = 4 ∨ j = 5 ∨ j = 6) (u : Supply R (node2M j f g) v C) :
    Supply R f v C ∧ Supply R g v C := by
  obtain ⟨l,r⟩ := bin_tag hj u.1
  constructor
  · refine ⟨l,fun t lt i hi => ?_⟩
    obtain ⟨w,d⟩ := bin_uses (g:=g) (f:=f) (t:=t) (i:=i) hj (.inl ⟨lt,hi⟩)
    exact u.2 t w i d
  refine ⟨r,fun t lt i hi => ?_⟩
  obtain ⟨w,d⟩ := bin_uses (f:=f) (g:=g) (t:=t) (i:=i) hj (.inr ⟨lt,hi⟩)
  exact u.2 t w i d

theorem Inventory.bind (h : Inventory R) (hj : j = 7 ∨ j = 8)
    (u : Supply R (node2M j s f) v C) (ext : Keeps C H) (z : IssuedAt s a H k) :
    Supply R f (extend v s a H k) H := by
  refine ⟨bind_tag hj u.1,fun t lt i hi => ?_⟩
  have old (l : M) (e : (if s = t then S l else l) = i) :
      R (extend v s a H k) H t i := by
    have d : Uses f t (if s = t then S l else l) := by rw [e]; exact ⟨lt,hi⟩
    obtain ⟨w,q⟩ := bind_uses hj d
    rw [← e]
    exact h.later _ _ _ _ _ _ _ z (h.push _ _ _ _ _ ext (u.2 _ w _ q))
  by_cases e : s = t
  · subst t
    by_cases b : i = Z
    · rw [b]; exact h.here _ _ _ _ _ z
    exact old _ (by rw [ite_eq_left rfl,pos b])
  exact old i (ite_eq_right e)

#print axioms ready_qf
#print axioms Inventory.seed
#print axioms Inventory.bind
end StockSponsor.PRA.Delayed.Covariance
