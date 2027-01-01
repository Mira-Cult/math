import NativeReaderClock.RawTypingKinds
import NativeReaderClock.NormalizedReader
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeQuery.NativeReaderClock
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Kind levelKind CN)
open NativeQuery.NativeAnnotationErasure
open Aperture.Tier Aperture.Tier.Native
abbrev RTy := NativeLongAsk.Ty

def kindLevel : Kind→Nat
  | .star=>0
  | .arr a _=>kindLevel a+1

theorem kindLevelExact (j : Nat) : kindLevel (levelKind j)=j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [kindLevel,levelKind,ih]

def rawKind (ctx : Nat→Nat) : RTy→Nat
  | .var i=>ctx i
  | .lam k _=>kindLevel k+1
  | _=>0

theorem rawKindExact {k j : Nat} {ctx : Nat→Nat} {a : RTy}
    (h : RawLongTy k ctx a j) : rawKind ctx a=j := by
  cases h <;> simp_all [rawKind,kindLevelExact]

def localIndex (ctx : Nat→Nat) : Nat→Nat
  | 0=>0
  | i+1=>localIndex (ctx ∘ Nat.succ) i + if ctx 0=ctx (i+1) then 1 else 0

/-- The direct finite ladder normalization operation into the actual
long addressed grammar. Positive results represent their proper body
under the one implicit lower-kind binder. Every original universal
inserts the already closed, unthunked N type. -/
def normalizeType (ctx : Nat→Nat) : RTy→Ty
  | .var i=>Alias.long (ctx i) (localIndex ctx i)
  | .arr a b=>.arr (normalizeType ctx a) (normalizeType ctx b)
  | .all j b=>.all (kindLevel j) (.arr N (normalizeType (setExtend (kindLevel j) ctx) b))
  | .lam j b=>normalizeType (setExtend (kindLevel j) ctx) b
  | .app f a=>inst (rawKind ctx a) 0 (normalizeType ctx a) (normalizeType ctx f)

theorem normalizeCN (ctx : Nat→Nat) : normalizeType ctx CN=thunkCN := rfl

theorem normalizeAll (ctx : Nat→Nat) (j : Nat) (b : RTy) :
    normalizeType ctx (.all (levelKind j) b)=.all j (.arr N (normalizeType (setExtend j ctx) b)) := by
  rw [normalizeType,kindLevelExact]

theorem normalizeApp {g : Nat} {ctx : Nat→Nat} {a f : RTy} {j : Nat} (h : RawLongTy g ctx a j) :
    normalizeType ctx (.app f a)=inst j 0 (normalizeType ctx a) (normalizeType ctx f) := by
  rw [normalizeType,rawKindExact h]

/-- Exact remaining normalization obligations, on the original raw
ladder judgments. These are explicit syntactic equalities rather than
any semantic termination, ordinal, or compilation assumption. -/
structure NormalizationLaws (g : Nat) : Prop where
  weakening : ∀ ctx j a,RawLongTy (g+2) ctx a 0→
    normalizeType (setExtend j ctx) (a.ren (·+1))=rename (bump j) (normalizeType ctx a)
  substitution : ∀ ctx j b a,(∀ i,(kindSort (ctx i)).level<g+2)→RawLongTy (g+2) (setExtend j ctx) b 0→RawLongTy (g+2) ctx a j→
    normalizeType ctx (b.plug a)=inst j 0 (normalizeType ctx a) (normalizeType (setExtend j ctx) b)
  conversion : ∀ ctx a b,(∀ i,(kindSort (ctx i)).level<g+2)→RawLongTy (g+2) ctx a 0→RawTyFwd a b→normalizeType ctx a=normalizeType ctx b

theorem normalizedCtxWeak {g : Nat} (H : NormalizationLaws g) {ctx : Nat→Nat} {Γ : List RTy}
    (hΓ : RawCtxWell (g+2) ctx Γ) (j : Nat) :
    (Γ.map (fun a=>a.ren (·+1))).map (normalizeType (setExtend j ctx))=
      (Γ.map (normalizeType ctx)).map (rename (bump j)) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply]
  obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp ha
  exact H.weakening _ _ _ (hΓ _ _ hi)

/-- The exact raw typing induction once the three type annotation
normalization equalities are supplied. This yields actual normalized
reader certificates for arbitrary original terms, not merely source
compiler images. The only hypotheses in H are stated above; no clock
or semantic premise is hidden in H. -/
theorem normalizeRawTyping {g : Nat} (H : NormalizationLaws g) {ctx : Nat→Nat}
    {Γ : List RTy} {t : Term} {a : RTy}
    (h : RawTypedFwd (g+2) ctx Γ t a) (hc : ∀ i,(kindSort (ctx i)).level<g+2)
    (hΓ : RawCtxWell (g+2) ctx Γ) :
    Nonempty (NormalizedCheck g (Γ.map (normalizeType ctx)) (shape t) (normalizeType ctx a)) := by
  induction h with
  | var e=>exact ⟨.var (by rw [List.getElem?_map,e];rfl)⟩
  | lam ha _ ih=>
    obtain ⟨d⟩:=ih hc (rawCtxCons hΓ ha)
    exact ⟨.lam d⟩
  | app _ _ ihf ihx=>
    obtain ⟨f⟩:=ihf hc hΓ
    obtain ⟨x⟩:=ihx hc hΓ
    exact ⟨.app f x⟩
  | @gen ctx Γ n b m hn ht ih=>
    have hd := ih (extendedKindBound hc hn) (rawCtxWeak hΓ _)
    rw [normalizedCtxWeak H hΓ] at hd
    obtain ⟨d⟩:=hd
    have hj : n≤g := by rw [kindSortLevel] at hn;omega
    rw [normalizeAll]
    exact ⟨.gen hj d⟩
  | @spec ctx Γ f n b a hf ha ih=>
    have hd := ih hc hΓ
    rw [normalizeAll] at hd
    obtain ⟨d⟩:=hd
    have hj : n≤g := by have h:=rawKindBound (by omega) ha;rw [kindSortLevel] at h;omega
    have hb := (rawAllInv (rawTypedResult hf hc hΓ)).2
    rw [H.substitution _ _ _ _ hc hb ha]
    exact ⟨.spec _ hj d⟩
  | ask _ ih=>
    obtain ⟨d⟩:=ih hc hΓ
    rw [normalizeType,normalizeCN] at d
    exact ⟨.ask d⟩
  | conv ht e ih=>
    rw [←H.conversion _ _ _ hc (rawTypedResult ht hc hΓ) e]
    exact ih hc hΓ

theorem normalizeRawRoot {g : Nat} (H : NormalizationLaws g) {t : Term} {a : RTy}
    (h : RawTypedFwd (g+2) (fun _=>0) [] t a) :
    Nonempty (NormalizedCheck g [] (shape t) (normalizeType (fun _=>0) a)) :=
  normalizeRawTyping H h (by intro i; simp [kindSortLevel]) (by intro i a e; simp at e)

#print axioms normalizeRawTyping
#print axioms normalizeRawRoot
end NativeQuery.NativeReaderClock
