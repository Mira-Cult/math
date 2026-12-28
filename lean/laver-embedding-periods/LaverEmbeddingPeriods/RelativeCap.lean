import LaverEmbeddingPeriods.RelativeOrbit
import LaverEmbeddingPeriods.RelativePieces
import LaverEmbeddingPeriods.UpperTail

/-! The bounded-range variant. T is only an absolute ordinal ceiling;
M need not equal the entire rank H(T). Above Γ the target really is
relative. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y M N : V} {F f p : V → V}

open LaverTools.FiniteLD.Doubling
open Binary

theorem from_ranges (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (sep : Intersect m) (k : Ranks m H T) (ot : Ordinal m T)
    (st : m S T) (limS : OpenEnd m S)
    (tr : Transitive m M) (small : Sub m M (H T))
    (E : Elementary m (H S) M F) (ℓ : Nat) (r : Nat → V)
    (low : ∀ i, i≤ℓ+1 → m (r i) S)
    (next : ∀ i, i<ℓ+1 → F (r i)=r (i+1))
    (moved : F (r 0) ≠ r 0) (fixed : ∀ x, m x (r 0) → F x=x)
    (cap : AtCap m M (r (ℓ+1))) : AtHeight.{u,u} ℓ := by
  let γ := r (ℓ+1)
  let η := F γ
  let D := H γ
  let N := F D
  have h := k.cut ot st
  have os := ot.child st
  have src := h.trans os
  have W := h.tower os limS wf ext dbl sep
  have z := low 0 (Nat.zero_le _)
  have zo := W.low _ z
  have start := (E.rise src tr wf ext zo (os.child z)).resolve_left moved
  have pairs := paired_target ext dbl src tr E (d:=d)
    (fun _ _ xs ys => W.low_pair xs ys) zo
  have closed := cap.shorter wf tr ⟨_,E.1 _ zo⟩
  have first (i : Nat) (hi : i≤ℓ+1) : m (r i) (F (r i)) :=
    moving h os E wf r start i
      (fun j hj => low j (Nat.le_trans hj hi))
      (fun j hj => next j (Nat.lt_of_lt_of_le hj hi))
  have up (i : Nat) (hi : i<ℓ+1) : m (r i) (r (i+1)) := by
    have hit := first i (Nat.le_of_lt hi)
    rwa [next i hi] at hit
  have below := proper os r (ℓ+1) low up
  have gs : m γ S := low (ℓ+1) (Nat.le_refl _)
  have og := os.child gs
  have size (i : Nat) (hi : i≤ℓ+1) : Sub m (r i) γ := by
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · rw [eq]
      exact incl _
    · exact og.1 _ (below _ lt)
  have level (c : V) (cs : m c S) :=
    transported_level wf ext dbl sep k ot st limS tr small E cs
  obtain ⟨live,sub,bound,seen⟩ := relative_chain wf ext dbl h os tr pairs
    closed E (fun c cs => (level c cs).2) r start fixed (ℓ+1) low size next
  obtain ⟨dm,all⟩ := seen (Nat.zero_lt_succ ℓ)
  have hg := h.cut os gs
  have Wg := hg.tower og live.2 wf ext dbl sep
  have zγ := below 0 (Nat.zero_lt_succ ℓ)
  obtain ⟨a,az,liveA⟩ := critical_domain E src tr zo start fixed
  have tall : TallIn m d (H S) γ :=
    ⟨live,⟨a,og.1 _ zγ _ az,liveA⟩,fun A ag => bound A (Wg.low A ag)⟩
  have cf := tall.countable W.toLayers wf (W.low γ gs) og
  have et : m η T := (level _ gs).1
  have real : Relative m M (H η) N := (level _ gs).2
  have top : OpenEnd m η := (live_image E src tr (W.low γ gs) live).2
  have ge : m γ η := first (ℓ+1) (Nat.le_refl _)
  have oe := ot.child et
  have he := k.cut ot et
  have We := he.tower oe top wf ext dbl sep
  have dn : m D N := (real D).mpr ⟨he.1.above ge,dm⟩
  have nm : m N M := E.1 _ (h.1.above gs)
  have tn : Transitive m N := E.transitive src tr (h.1.above gs) Wg.trans
  have J : Elementary m D N F := small_set E src tr (h.1.above gs)
  refine ⟨V,Idx m γ,m,d,D,N,γ,levels m γ H,fun i => i.val,F,r,
    Wg,names_all m γ,hg.step,cf,tn,dn,sub,J,?_,fixed,?_,?_,rfl⟩
  · intro i
    exact relative_piece We.toLayers real tr pairs nm dn Wg.trans tn J all (Wg.layer i)
  · exact fun i hi => next i (Nat.lt_succ_of_le hi)
  · exact fun i hi => below i (Nat.lt_succ_of_le hi)

/-- Mathematical input data, not a packaged ultrafilter axiom. -/
def RangeEmbedding (n : Nat) : Prop :=
  ∃ (U : Type u) (q : Rel U) (p : U → U → U) (L : U → U)
    (lam μ target : U) (e : U → U) (r : Nat → U),
    WellFounded q ∧ Ext q ∧ Double q p ∧ Intersect q ∧
    Ranks q L μ ∧ Ordinal q μ ∧ q lam μ ∧ OpenEnd q lam ∧
    Transitive q target ∧ Sub q target (L μ) ∧ Elementary q (L lam) target e ∧
    (∀ i, i≤n → q (r i) lam) ∧ (∀ i, i<n → e (r i)=r (i+1)) ∧
    e (r 0)≠r 0 ∧ (∀ x, q x (r 0) → e x=x) ∧ AtCap q target (r n)

theorem RangeEmbedding.height {ℓ : Nat} (A : RangeEmbedding.{u} (ℓ+1)) :
    AtHeight.{u,u} ℓ := by
  obtain ⟨_,_,_,_,_,_,_,_,r,wf,ext,dbl,sep,k,ot,st,limS,tr,small,E,low,next,
     moved,fixed,cap⟩ := A
  exact from_ranges wf ext dbl sep k ot st limS tr small E ℓ r low next moved fixed cap

theorem RangeEmbedding.amplify {ℓ : Nat} (A : RangeEmbedding.{u} (ℓ+1)) :
    ∃ n, 1 ≤ n ∧ 2^g ℓ ≤ (firstPhase n).period :=
  A.height.period

theorem relative_unbounded
    (cofinal : ∀ k : Nat, ∃ ℓ, k≤ℓ ∧ RangeEmbedding.{u} (ℓ+1)) :
    ∀ k : Nat, ∃ n, 1 ≤ n ∧ 2^k ≤ (firstPhase n).period := by
  apply unbounded.{u,u}
  intro k
  obtain ⟨l,kl,h⟩ := cofinal k
  exact ⟨l,kl,h.height⟩

#print axioms from_ranges
#print axioms RangeEmbedding.amplify
#print axioms relative_unbounded
#check from_ranges
#check RangeEmbedding.amplify
#check relative_unbounded

end LaverCopy.Traces.Cumulative
