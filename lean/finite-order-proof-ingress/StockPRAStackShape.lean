import StockPRAStackShapeGo
import StockFillFrozen

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackShape
open Bridge Code
open StockStackGo (n0 n1 n2 f_ite unary_model)
open StockStackScore (work node2_model node3_model)
open StockStackEffect (SafeOne roster roster_cons roster_error raw_effect depth depth_zero depth_cons
  depth_none positive_depth job_effect)
open StockStackShapeGo (g_ite go_shape_any)
open StockWordFields (match_model field_model tail_model push_model)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem unary_room (d r : M)
    (v : roster r (cond (depth d) Z (S (depth d))) = S O) :
    d ≠ Z ∧ roster r (S (depth d)) = S O := by
  have nz : d ≠ Z := by
    intro k
    rw [k,depth_zero,condZ,roster_error] at v
    exact Equations.nz _ v.symm
  have pos : depth d ≠ Z := fun e => nz ((depth_none _).mp e)
  rw [condNZ pos] at v
  exact ⟨nz,v⟩

theorem binary_room (d r : M)
    (v : roster r (cond (P (depth d)) Z (depth d)) = S O) :
    d ≠ Z ∧ tail d ≠ Z ∧ roster r (depth d) = S O := by
  have nz : d ≠ Z := by
    intro k
    rw [k,depth_zero,predZ,condZ,roster_error] at v
    exact Equations.nz _ v.symm
  have pr : P (depth d) = depth (tail d) := by rw [positive_depth d nz,predS]
  have nzt : tail d ≠ Z := by
    intro k
    rw [pr,k,depth_zero,condZ,roster_error] at v
    exact Equations.nz _ v.symm
  have np : P (depth d) ≠ Z := fun e => nzt ((depth_none _).mp (pr.symm.trans e))
  rw [condNZ np] at v
  exact ⟨nz,nzt,v⟩

theorem unary_shape (r d y : M)
    (ok : roster r (cond (depth d) Z (S (depth d))) = S O) :
    roster r (S (depth (consN y (tail d)))) = S O := by
  obtain ⟨nz,h⟩ := unary_room d r ok
  rw [depth_cons,← positive_depth d nz]
  exact h

theorem binary_shape (r d y : M)
    (ok : roster r (cond (P (depth d)) Z (depth d)) = S O) :
    roster r (S (depth (consN y (tail (tail d))))) = S O := by
  obtain ⟨nz,nzt,h⟩ := binary_room d r ok
  rw [depth_cons,← positive_depth (tail d) nzt,← positive_depth d nz]
  exact h

theorem bind_shape (r d x g : M)
    (ok : roster r (cond (depth d) Z (S (depth d))) = S O) :
    roster (consN (work x g) r) (S (depth (tail d))) = S O := by
  obtain ⟨nz,h⟩ := unary_room d r ok
  rw [roster_cons,job_effect,← positive_depth d nz]
  exact h

theorem act_shape_any {k : Nat} (w r d : PR k) (a : Fin k → M)
    (h : SafeOne (consN (eval w a) (eval r a)) (eval d a)) :
    let t := eval (StockSponsor.Number.act w r d) a
    SafeOne (F t) (G t) := by
  unfold SafeOne at h ⊢
  rw [roster_cons,raw_effect,condS,predS] at h
  unfold StockSponsor.Number.act
  simp only [match_model,pairE,push_model,node2_model,node3_model,unary_model,field_model,tail_model,
    oneE,Equations.zero,f_ite,g_ite,fstPair,sndPair]
  let op := n0 (eval w a)
  by_cases h0 : op = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    rw [go_shape_any]
    rw [ite_eq_left h0] at h
    exact h
  rw [ite_eq_right h0,ite_eq_right h0]
  rw [ite_eq_right h0] at h
  by_cases h1 : op = lit 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    rw [ite_eq_left h1] at h
    exact binary_shape _ _ _ h
  rw [ite_eq_right h1,ite_eq_right h1]
  rw [ite_eq_right h1] at h
  by_cases h2 : op = lit 2
  · rw [ite_eq_left h2,ite_eq_left h2]
    rw [ite_eq_left h2] at h
    exact unary_shape _ _ _ h
  rw [ite_eq_right h2,ite_eq_right h2]
  rw [ite_eq_right h2] at h
  by_cases h3 : op = lit 3
  · rw [ite_eq_left h3,ite_eq_left h3]
    rw [ite_eq_left h3] at h
    exact binary_shape _ _ _ h
  rw [ite_eq_right h3,ite_eq_right h3]
  rw [ite_eq_right h3] at h
  by_cases h4 : op = lit 4
  · rw [ite_eq_left h4,ite_eq_left h4]
    rw [ite_eq_left h4] at h
    exact unary_shape _ _ _ h
  rw [ite_eq_right h4,ite_eq_right h4]
  rw [ite_eq_right h4] at h
  by_cases h5 : op = lit 5
  · rw [ite_eq_left h5,ite_eq_left h5]
    rw [ite_eq_left h5] at h
    exact binary_shape _ _ _ h
  rw [ite_eq_right h5,ite_eq_right h5]
  rw [ite_eq_right h5] at h
  by_cases h6 : op = lit 6
  · rw [ite_eq_left h6,ite_eq_left h6]
    rw [ite_eq_left h6] at h
    exact binary_shape _ _ _ h
  rw [ite_eq_right h6,ite_eq_right h6]
  rw [ite_eq_right h6] at h
  change roster (consN (work _ _) (eval r a)) (S (depth (tail (eval d a)))) = S O
  exact bind_shape _ _ _ _ h

theorem tick_shape (s : M) (ok : SafeOne (F s) (G s)) :
    SafeOne (F (at1 StockSponsor.Number.tick s)) (G (at1 StockSponsor.Number.tick s)) := by
  by_cases h : F s = Z
  · rw [StockStackTick.tick_freeze s h]
    exact ok
  let a := push s Fin.elim0
  let b := one first (PR.proj (0 : Fin 1))
  have w : eval b a = F s := by
    change eval (one first (.proj 0)) a = F s
    rw [oneE,Equations.proj]
    rfl
  have fd : eval (one second (PR.proj (0 : Fin 1))) a = G s := by
    rw [oneE,Equations.proj]
    rfl
  have fh : eval (field b 0) a = head (F s) := by
    rw [field_model,w]
    rfl
  have ft : eval (one tailPR b) a = tail (F s) := by rw [oneE,w,tail_model]
  have hh : SafeOne (consN (eval (field b 0) a) (eval (one tailPR b) a))
      (eval (one second (.proj 0)) a) := by
    rw [fh,ft,fd,cons_eta (F s) h]
    exact ok
  change SafeOne (F (eval StockSponsor.Number.tick a)) (G (eval StockSponsor.Number.tick a))
  rw [StockSponsor.Number.tick,chooseE,w,condNZ h]
  exact act_shape_any _ _ _ _ hh

theorem run_shape (s n : M) (ok : SafeOne (F s) (G s)) :
    SafeOne (F (run StockSponsor.Number.tick n s)) (G (run StockSponsor.Number.tick n s)) := by
  refine Model.induction (fun i => SafeOne (F (run StockSponsor.Number.tick i s))
    (G (run StockSponsor.Number.tick i s))) ?_ ?_ ?_ n
  · unfold SafeOne roster StockLeftFold.out StockLeftFold.scan depth StockBoundedFold.out
      StockBoundedFold.scan F G run
    pra_matrix
  · rwa [runZ]
  · intro i old
    rw [runS]
    exact tick_shape _ old

theorem fill_singleton (x g : M) (nz : x ≠ Z) :
    run StockSponsor.Number.tick (x ⊕ₚ x) (StockFillFrozen.start x g) =
      pairN Z (consN (at2 StockSponsor.Number.fillPR x g) Z) := by
  let s := StockFillFrozen.start x g
  let t := run StockSponsor.Number.tick (x ⊕ₚ x) s
  have b : SafeOne (F s) (G s) := by
    change SafeOne (F (pairN _ _)) (G (pairN _ _))
    rw [fstPair,sndPair]
    exact StockStackEffect.start_safe x g
  have h : SafeOne (F t) (G t) := run_shape s _ b
  have z : F t = Z := StockStackTermination.positive_singleton_exact x g nz
  rw [z] at h
  have exactResult := StockStackEffect.finish_singleton _ h
  change t = _
  rw [StockFillFrozen.shape]
  change t = pairN Z (consN (head (G t)) Z)
  rw [← exactResult,← z,StockPairRaw.pair_eta]

#print axioms act_shape_any
#print axioms tick_shape
#print axioms fill_singleton
end Aperture.PRA.StockStackShape
