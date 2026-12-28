import LaverEmbeddingPeriods.CriticalOrbit
import LaverEmbeddingPeriods.UpperTail

/-! From one elementary embedding between full cumulative ranks.
Here the critical orbit through n=ℓ+1 lies below the source height;
the following image need not. Neither regularity nor V_γ ≺ V_η
nor a bounded graph supplier occurs among the hypotheses. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {S T : V} {F : V → V}

open LaverTools.FiniteLD.Doubling

theorem from_ranks (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (sep : Intersect m) (k : Ranks m H T) (ot : Ordinal m T)
    (st : m S T) (limS : OpenEnd m S) (limT : OpenEnd m T)
    (E : Elementary m (H S) (H T) F) (ℓ : Nat) (r : Nat → V)
    (low : ∀ i, i≤ℓ+1 → m (r i) S)
    (next : ∀ i, i<ℓ+1 → F (r i)=r (i+1))
    (moved : F (r 0) ≠ r 0) (fixed : ∀ x, m x (r 0) → F x=x) :
    AtHeight.{u,u} ℓ := by
  let γ := r (ℓ+1)
  let η := F γ
  have h := k.cut ot st
  have os := ot.child st
  have src := h.trans os
  have tgt := k.trans ot
  have first (i : Nat) (hi : i≤ℓ+1) : m (r i) (F (r i)) :=
    climb h k os ot wf ext E r moved i
      (fun j hj => low j (Nat.le_trans hj hi))
      (fun j hj => next j (Nat.lt_of_lt_of_le hj hi))
  have up (i : Nat) (hi : i<ℓ+1) : m (r i) (r (i+1)) := by
    have hit := first i (Nat.le_of_lt hi)
    rwa [next i hi] at hit
  have below := proper os r (ℓ+1) low up
  have gs : m γ S := low (ℓ+1) (Nat.le_refl _)
  have et : m η T := h.image_below k os ot wf ext E gs
  have ge : m γ η := first (ℓ+1) (Nat.le_refl _)
  have og := os.child gs
  have oe := ot.child et
  have tal : TallIn m d (H S) γ :=
    all_tall h os wf ext dbl tgt (h.1.mono k.1 (ot.1 S st)) E r
      (first 0 (Nat.zero_le _)) fixed (ℓ+1) low next
  have cf := tal.countable (h.tower os limS wf ext dbl sep).toLayers wf
    (h.contains os wf _ gs) og
  have top : OpenEnd m η := (live_image E src tgt (h.contains os wf _ gs) tal.1).2
  have hg := h.cut os gs
  have he := k.cut ot et
  have Wg := hg.tower og tal.1.2 wf ext dbl sep
  have We := he.tower oe top wf ext dbl sep
  have comm (c : V) (cs : m c S) := h.image k os ot limS limT wf ext dbl sep E cs
  have img : F (H γ)=H η := comm _ gs
  have sub : Elementary m (H γ) (H η) id := by
    rw [←img]
    exact adjacent h os wf ext dbl tgt E comm
      r fixed (ℓ+1) low next
  have J : Elementary m (H γ) (H η) F := by
    rw [←img]
    exact small_set E src tgt (h.1.above gs)
  have resident := he.1.above ge
  refine ⟨V,Idx m γ,m,d,H γ,H η,γ,levels m γ H,fun i => i.val,F,r,
    Wg,names_all m γ,hg.step,cf,We.trans,resident,sub,J,?_,fixed,?_,?_,rfl⟩
  · intro i
    exact resident_piece We.toLayers resident Wg.trans J (Wg.layer i)
  · exact fun i hi => next i (Nat.lt_succ_of_le hi)
  · exact fun i hi => below i (Nat.lt_succ_of_le hi)

/-- Ambient E(n). The comparison with a particular arithmetized
presentation is **not** an identification of proof predicates. -/
def RankEmbedding (n : Nat) : Prop :=
  ∃ (U : Type u) (q : Rel U) (p : U → U → U) (L : U → U)
    (lam μ : U) (e : U → U) (r : Nat → U),
    WellFounded q ∧ Ext q ∧ Double q p ∧ Intersect q ∧
    Ranks q L μ ∧ Ordinal q μ ∧ q lam μ ∧ OpenEnd q lam ∧ OpenEnd q μ ∧
    Elementary q (L lam) (L μ) e ∧
    (∀ i, i≤n → q (r i) lam) ∧ (∀ i, i<n → e (r i)=r (i+1)) ∧
    e (r 0)≠r 0 ∧ (∀ x, q x (r 0) → e x=x)

theorem RankEmbedding.height {ℓ : Nat} (A : RankEmbedding.{u} (ℓ+1)) :
    AtHeight.{u,u} ℓ := by
  obtain ⟨_,_,_,_,_,_,_,r,wf,ext,dbl,sep,k,ot,st,limS,limT,E,low,next,moved,fixed⟩ := A
  exact from_ranks wf ext dbl sep k ot st limS limT E ℓ r low next moved fixed

theorem RankEmbedding.amplify {ℓ : Nat} (A : RankEmbedding.{u} (ℓ+1)) :
    ∃ n, 1 ≤ n ∧ 2^g ℓ ≤ (firstPhase n).period :=
  A.height.period

theorem rank_unbounded (cofinal : ∀ k : Nat, ∃ ℓ, k≤ℓ ∧ RankEmbedding.{u} (ℓ+1)) :
    ∀ k : Nat, ∃ n, 1 ≤ n ∧ 2^k ≤ (firstPhase n).period := by
  apply unbounded.{u,u}
  intro k
  obtain ⟨l,kl,h⟩ := cofinal k
  exact ⟨l,kl,h.height⟩

#print axioms from_ranks
#print axioms RankEmbedding.amplify
#print axioms rank_unbounded
#check from_ranks
#check RankEmbedding.amplify
#check rank_unbounded

end LaverCopy.Traces.Cumulative
