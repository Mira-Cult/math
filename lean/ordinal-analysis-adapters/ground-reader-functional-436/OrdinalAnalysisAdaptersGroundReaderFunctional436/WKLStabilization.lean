import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLPrefix
/-! Coherence of finite least-node approximations: at a fixed level,
ancestor names are monotone as the search depth grows and eventually
stabilize. No computable modulus is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.RelativeFrontend
open L2Logic.WKL0 Ground.Small.Op

theorem ancestorMono {k l : Nat} (h : k≤l) (n : Nat) :
    ancestor k n≤ancestor l n := by
  induction n with
  | zero=>exact h
  | succ n ih=>simp only [ancestor]; omega

theorem ancestorStep (k n : Nat) :
    ancestor (k/2) n=ancestor k (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [ancestor,ih]

theorem prefixDepthMono (f : Oracle) (d m : Nat) (md : m≤d)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    run prefixRead f d m≤run prefixRead f (d+1) m := by
  have h:=finiteNodeExact f (d+1) tree unbounded
  have large : 2≤val finiteNode f (d+1) := by
    have w:=h.1.1
    rw [Nat.pow_succ] at w
    have pos : 0<2^d:=Nat.pow_pos (by decide)
    omega
  have le:= (finiteNodeExact f d tree unbounded).2.2
      (val finiteNode f (d+1)/2) (layerParent h.1) (parentMem tree large h.2.1)
  rw [prefixReadExact,prefixReadExact,show d+1-m=d-m+1 by omega,←ancestorStep]
  exact ancestorMono le (d-m)

theorem prefixDepthLE (f : Oracle) (a b m : Nat) (ma : m≤a) (ab : a≤b)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    run prefixRead f a m≤run prefixRead f b m := by
  induction b with
  | zero=>
    have eq : a=0:=by omega
    subst a
    exact Nat.le_refl _
  | succ b ih=>
    by_cases h : a=b+1
    · subst a; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (prefixDepthMono f b m (by omega) tree unbounded)

/-- This maximum argument supplies an existential stabilization depth,
not a term computing it. -/
theorem prefixEventuallyStable (f : Oracle) (m : Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    ∃ d≥m,∀ e≥d,run prefixRead f e m=run prefixRead f d m := by
  let P (v : Nat) := ∃ d≥m,run prefixRead f d m=v
  have existsP : ∃ v,P v := ⟨_,m,Nat.le_refl _,rfl⟩
  have bound : ∀ v,P v→v<2^(m+1) := by
    rintro v ⟨d,md,rfl⟩
    exact (prefixReadLayer f d m md tree unbounded).2.2
  have maxLemma : ∀ N,(∃ v,P v)→(∀ v,P v→v≤N)→∃ v,P v ∧ ∀ w,P w→w≤v := by
    intro N
    induction N with
    | zero=>
      rintro ⟨v,hv⟩ b
      exact ⟨v,hv,fun w hw=>by have := b w hw; omega⟩
    | succ N ih=>
      intro ex bd
      by_cases yes : P (N+1)
      · exact ⟨N+1,yes,bd⟩
      · apply ih ex
        intro v hv
        have h:=bd v hv
        by_cases e : v=N+1
        · subst v; exact False.elim (yes hv)
        · omega
  obtain ⟨v,hv,maxv⟩:=maxLemma (2^(m+1)) existsP
    (fun v h=>Nat.le_of_lt (bound v h))
  obtain ⟨d,md,eq⟩:=hv
  refine ⟨d,md,fun e de=>?_⟩
  have upper:=maxv (run prefixRead f e m) ⟨e,by omega,rfl⟩
  have lower:=prefixDepthLE f d e m md de tree unbounded
  omega

theorem finiteRosterStable (f : Oracle) (ms : List Nat)
    (tree : IsTree (fun k=>f k=0)) (unbounded : IsUnbounded (fun k=>f k=0)) :
    ∃ d,∀ m∈ms,m≤d ∧ ∀ e≥d,run prefixRead f e m=run prefixRead f d m := by
  induction ms with
  | nil=>exact ⟨0,by simp⟩
  | cons m ms ih=>
    obtain ⟨a,ma,ha⟩:=prefixEventuallyStable f m tree unbounded
    obtain ⟨b,hb⟩:=ih
    refine ⟨max a b,fun x hx=>?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨by omega,fun e he=>?_⟩
      exact (ha e (by omega)).trans (ha (max a b) (by omega)).symm
    · obtain ⟨xb,hx⟩:=hb x hx
      refine ⟨by omega,fun e he=>?_⟩
      exact (hx e (by omega)).trans (hx (max a b) (by omega)).symm

#print axioms prefixDepthMono
#print axioms prefixEventuallyStable
#print axioms finiteRosterStable
end Ground.RelativeFrontend
