import ParameterFreeReadersCoding.ChronologicalIteration

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

/-- The source ordinary numerical operations are unchanged except
for the distinguished addressed oracle code. -/
def addressedOp (source : List (PR 2)) (p : PR 2) (g : Nat → Nat) (readCode : Nat) : Op :=
  fun c a b => if c=readCode then g a else Numeric.dispatch (combinedDispatcher source p) c a b

/-- A source closure is related to the actual CPS-translated closure
under an arbitrary renaming into its finite target environment. -/
inductive VMatch (readCode : Nat) (C : ServiceCodes) : Value → Value → Prop where
  | num (n : Nat) : VMatch readCode C (.num n) (.num n)
  | lam {t e E ρ} : (∀ i v, e[i]?=some v → ∃ w, E[ρ i]?=some w) →
      (∀ i v w, e[i]?=some v → E[ρ i]?=some w → VMatch readCode C v w) →
      VMatch readCode C (.lam t e)
        (.lam ((translate readCode (readService C) t).rename (Ty.liftRen ρ)) E)
  | poly {t e E ρ} : (∀ i v, e[i]?=some v → ∃ w, E[ρ i]?=some w) →
      (∀ i v w, e[i]?=some v → E[ρ i]?=some w → VMatch readCode C v w) →
      VMatch readCode C (.poly t e)
        (.poly ((translate readCode (readService C) t).rename ρ) E)

def EnvMatch (readCode : Nat) (C : ServiceCodes) (e E : List Value) (ρ : Nat → Nat) :=
  ∀ i v, e[i]?=some v → ∃ w, E[ρ i]?=some w ∧ VMatch readCode C v w

theorem EnvMatch.lift {readCode C e E ρ v w}
    (h : EnvMatch readCode C e E ρ) (ha : VMatch readCode C v w) :
    EnvMatch readCode C (v::e) (w::E) (Ty.liftRen ρ) := by
  intro i a hi
  cases i with
  | zero => simp at hi; subst a; exact ⟨_,rfl,ha⟩
  | succ i => exact h i a hi

theorem EnvMatch.prefixTwo {readCode C e E ρ}
    (h : EnvMatch readCode C e E ρ) (v w : Value) :
    EnvMatch readCode C e (v::w::E) (fun i => ρ i+2) := by
  intro i a ha
  exact h i a ha

/-- The source evaluation of a lambda body and its actual translated
target body are linked by applying the supplied translated closure. -/
theorem appFromBody {op p g t E q k R a E' tf tx}
    (hf : Stream.Eval op g tf E' q (.lam t E) q)
    (ha : Stream.Eval op g tx E' q a q)
    (h : CompHandles op p g t (a::E) q k R) :
    CompHandles op p g (.app tf tx) E' q k R := by
  apply h.transport
  intro v z hv
  obtain ⟨c,w,hc,hw,hv⟩ := hv
  exact ⟨c,w,.app hf ha (.beta hc),hw,hv⟩

theorem specFromBody {op p g t E q k R E' tf}
    (hf : Stream.Eval op g tf E' q (.poly t E) q)
    (h : CompHandles op p g t E q k R) :
    CompHandles op p g (.spec tf) E' q k R := by
  apply h.transport
  intro v z hv
  obtain ⟨c,w,hc,hw,hv⟩ := hv
  exact ⟨c,w,.spec hf hc,hw,hv⟩

end ParameterFreeReaders.CPS

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

theorem EnvMatch.exists_lookup {readCode C e E ρ}
    (h : EnvMatch readCode C e E ρ) : ∀ i v, e[i]?=some v → ∃ w, E[ρ i]?=some w :=
  fun i v hv => let ⟨w,hw,_⟩ := h i v hv; ⟨w,hw⟩

theorem EnvMatch.related_lookup {readCode C e E ρ}
    (h : EnvMatch readCode C e E ρ) : ∀ i v w, e[i]?=some v →
      E[ρ i]?=some w → VMatch readCode C v w := by
  intro i v w hv hw
  obtain ⟨w',hw',hr⟩ := h i v hv
  rw [hw] at hw'
  cases hw'
  exact hr

theorem EnvMatch.ofLookup {readCode C e E ρ}
    (h : ∀ i v, e[i]?=some v → ∃ w, E[ρ i]?=some w)
    (hr : ∀ i v w, e[i]?=some v → E[ρ i]?=some w → VMatch readCode C v w) :
    EnvMatch readCode C e E ρ := by
  intro i v hv
  obtain ⟨w,hw⟩ := h i v hv
  exact ⟨w,hw,hr i v w hv hw⟩

def SimEval (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (t : Term) (e : List Value) (v : Value) : Prop :=
  let C := codesAt source.length
  let op := Numeric.dispatch (combinedDispatcher source p)
  ∀ E ρ q k,
    EnvMatch readCode C e E ρ → GoodPrefix p g q →
    CompHandles op p g ((translate readCode (readService C) t).rename ρ)
      E q k (VMatch readCode C v)

def SimApply (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (f a v : Value) : Prop :=
  let C := codesAt source.length
  let op := Numeric.dispatch (combinedDispatcher source p)
  ∀ f' a' E tf tx q k, VMatch readCode C f f' → VMatch readCode C a a' →
    Stream.Eval op g tf E q f' q → Stream.Eval op g tx E q a' q →
    GoodPrefix p g q →
    CompHandles op p g (.app tf tx) E q k (VMatch readCode C v)

theorem simVar (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {i e v} (hv : e[i]?=some v) :
    SimEval source p g readCode (.var i) e v := by
  intro E ρ q k he hg
  obtain ⟨w,hw,hr⟩ := he i v hv
  exact retHandles (.var i) E ρ q k w _ hg hr (.var hw)

theorem simNum (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (n : Nat) (e : List Value) :
    SimEval source p g readCode (.num n) e (.num n) := by
  intro E ρ q k he hg
  exact retHandles (.num n) E ρ q k (.num n) _ hg (.num n) .num

theorem simLam (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (t : Term) (e : List Value) :
    SimEval source p g readCode (.lam t) e (.lam t e) := by
  intro E ρ q k he hg
  let C := codesAt source.length
  let E' := k::.num (storeCode (streamPrefix g q))::E
  let ρ' := fun i => ρ i+2
  have he' : EnvMatch readCode C e E' ρ' := he.prefixTwo _ _
  have hr := VMatch.lam (t:=t) (ρ:=ρ') (E:=E') he'.exists_lookup he'.related_lookup
  exact retHandles (.lam (translate readCode (readService C) t)) E ρ q k _ _ hg hr .lam

theorem simGen (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (t : Term) (e : List Value) :
    SimEval source p g readCode (.gen t) e (.poly t e) := by
  intro E ρ q k he hg
  let C := codesAt source.length
  let E' := k::.num (storeCode (streamPrefix g q))::E
  let ρ' := fun i => ρ i+2
  have he' : EnvMatch readCode C e E' ρ' := he.prefixTwo _ _
  have hr := VMatch.poly (t:=t) (ρ:=ρ') (E:=E') he'.exists_lookup he'.related_lookup
  exact retHandles (.gen (translate readCode (readService C) t)) E ρ q k _ _ hg hr .gen

theorem simBeta (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {t e a v}
    (ih : SimEval source p g readCode t (a::e) v) :
    SimApply source p g readCode (.lam t e) a v := by
  intro f' a' E tf tx q k hf ha ht hx hg
  cases hf with
  | @lam t e E' ρ he hr =>
    apply appFromBody ht hx
    exact ih _ _ q k ((EnvMatch.ofLookup he hr).lift ha) hg

end ParameterFreeReaders.CPS

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

theorem simApp (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {f x e vf va v}
    (ihf : SimEval source p g readCode f e vf)
    (ihx : SimEval source p g readCode x e va)
    (iha : SimApply source p g readCode vf va v) :
    SimEval source p g readCode (.app f x) e v := by
  intro E ρ q k he hg
  let C := codesAt source.length
  let T := translate readCode (readService C)
  change CompHandles _ _ _ ((bind (T f) (bind (T x).weaken (.app (.var 1) (.var 0)))).rename ρ)
    E q k _
  apply bindHandles (R:=VMatch readCode C vf)
  · exact ihf _ _ _ _ (he.prefixTwo _ _) hg
  · intro f' r hf' hg'
    apply bindHandles (R:=VMatch readCode C va)
    · rw [Term.weaken,Term.rename_comp]
      apply ihx
      · intro i v hv
        exact he i v hv
      · exact hg'
    · intro a' s ha' hg''
      change CompHandles _ _ _ (.app (.var 5) (.var 1)) _ s k _
      exact iha f' a' _ _ _ s k hf' ha' (.var rfl) (.var rfl) hg''

theorem simSpec (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {t e b ρ₀ v}
    (iht : SimEval source p g readCode t e (.poly b ρ₀))
    (ihb : SimEval source p g readCode b ρ₀ v) :
    SimEval source p g readCode (.spec t) e v := by
  intro E ρ q k he hg
  let C := codesAt source.length
  let T := translate readCode (readService C)
  change CompHandles _ _ _ ((bind (T t) (.spec (.var 0))).rename ρ) E q k _
  apply bindHandles (R:=VMatch readCode C (.poly b ρ₀))
  · exact iht _ _ _ _ (he.prefixTwo _ _) hg
  · intro w r hw hr
    cases hw with
    | @poly t e E' ρ' he' hm =>
      change CompHandles _ _ _ (.spec (.var 1)) _ r k _
      apply specFromBody (.var rfl)
      exact ihb _ _ _ _ (EnvMatch.ofLookup he' hm) hr

theorem CompHandles.mapResult {op p g t E q k R S}
    (h : CompHandles op p g t E q k R) (hm : ∀ v, R v → S v) :
    CompHandles op p g t E q k S := by
  rcases h with h|⟨a,r,ha,hg,hq,hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,r,hm a ha,hg,hq,hr⟩

theorem simPrim (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {c t u e a b}
    (iht : SimEval source p g readCode t e (.num a))
    (ihu : SimEval source p g readCode u e (.num b)) :
    SimEval source p g readCode (.prim c t u) e (.num (addressedOp source p g readCode c a b)) := by
  intro E ρ q k he hg
  let C := codesAt source.length
  let T := translate readCode (readService C)
  change CompHandles _ _ _ ((bind (T t) (bind (T u).weaken
    (if c=readCode then .app (readService C) (.var 1) else ret (.prim c (.var 1) (.var 0))))).rename ρ)
    E q k _
  apply bindHandles (R:=VMatch readCode C (.num a))
  · exact iht _ _ _ _ (he.prefixTwo _ _) hg
  · intro a' r ha' hg'
    cases ha' with
    | num =>
      apply bindHandles (R:=VMatch readCode C (.num b))
      · rw [Term.weaken,Term.rename_comp]
        apply ihu
        · intro i v hv
          exact he i v hv
        · exact hg'
      · intro b' s hb' hg''
        cases hb' with
        | num =>
          by_cases hc : c=readCode
          · simp only [hc,↓reduceIte,Term.rename,readServiceRename,addressedOp]
            let E' := [.num (storeCode (streamPrefix g s)),.num b,k,.num (storeCode (streamPrefix g r)),
              .num (storeCode (streamPrefix g r)),.num a,k,.num (storeCode (streamPrefix g q))]++E
            change CompHandles _ _ _ (.app (readService C) (.var 5)) E' s k _
            exact (readHandles source p g E' s a k (.var 5) hg'' (.var rfl)).mapResult
              (fun v hv => by subst v; exact .num _)
          · simp only [hc,↓reduceIte,addressedOp]
            apply retHandles
            · exact hg''
            · exact VMatch.num _
            · exact .prim (.var rfl) (.var rfl)

end ParameterFreeReaders.CPS


namespace ParameterFreeReaders.CPS
open Aperture.Bridge

def SimIterate (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (f : Value) (i n : Nat) (z v : Value) : Prop :=
  let C := codesAt source.length
  let op := Numeric.dispatch (combinedDispatcher source p)
  ∀ f' E ρ base, VMatch readCode C f f' → E[ρ 0]?=some f' →
    (∀ q k, GoodPrefix p g q → ValueHandles op p g base q k (VMatch readCode C z)) →
    ∀ q k, GoodPrefix p g q →
      ValueHandles op p g (buildLoop E ρ base i n) q k (VMatch readCode C v)

theorem loopAppendHandles (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {f f' z a w : Value} {E : List Value} {ρ : Nat → Nat}
    {base : Value} {i : Nat}
    (hf : VMatch readCode (codesAt source.length) f f')
    (hfE : E[ρ 0]?=some f')
    (hb : ∀ q k, GoodPrefix p g q →
      ValueHandles (Numeric.dispatch (combinedDispatcher source p)) p g base q k
        (VMatch readCode (codesAt source.length) z))
    (ihf : SimApply source p g readCode f (.num i) a)
    (iha : SimApply source p g readCode a z w) :
    ∀ q k, GoodPrefix p g q →
      ValueHandles (Numeric.dispatch (combinedDispatcher source p)) p g (loopAppend E ρ base i) q k
        (VMatch readCode (codesAt source.length) w) := by
  intro q k hg
  let C := codesAt source.length
  let op := Numeric.dispatch (combinedDispatcher source p)
  let E' := base::.num i::E
  let ρ' := Ty.liftRen (Ty.liftRen ρ)
  have hbody : CompHandles op p g (loopBody.rename ρ') E' q k (VMatch readCode C w) := by
    unfold loopBody
    apply bindHandles (R:=VMatch readCode C z)
    · exact (hb q _ hg).inEnv rfl
    · intro z' r hz' hg'
      apply bindHandles (R:=VMatch readCode C a)
      · change CompHandles _ _ _ (.app (.var (ρ 0+8)) (.var 7)) _ r _ _
        exact ihf f' (.num i) _ _ _ r _ hf (.num _) (.var hfE) (.var rfl) hg'
      · intro a' s ha' hg''
        change CompHandles _ _ _ (.app (.var 1) (.var 5)) _ s k _
        exact iha a' z' _ _ _ s k ha' hz' (.var rfl) (.var rfl) hg''
  apply valueHandlesFromEval (t:=loopBody.rename ρ') (E:=E')
  · unfold loopAppend loopBody
    simp only [Term.rename,bindRename,lambdaValue]
    exact .lam
  · exact hbody

theorem simLoopZero (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) (f : Value) (i : Nat) (z : Value) :
    SimIterate source p g readCode f i 0 z z := by
  intro f' E ρ base hf he hb q k hg
  exact hb q k hg

theorem simLoopSucc (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {f z a w v : Value} {i n : Nat}
    (ihf : SimApply source p g readCode f (.num i) a)
    (iha : SimApply source p g readCode a z w)
    (ihn : SimIterate source p g readCode f (i+1) n w v) :
    SimIterate source p g readCode f i (n+1) z v := by
  intro f' E ρ base hf he hb q k hg
  have hstep := loopAppendHandles source p g readCode hf he hb ihf iha
  rw [←buildLoopShift]
  exact ihn f' E ρ (loopAppend E ρ base i) hf he hstep q k hg

end ParameterFreeReaders.CPS

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

/-- Execute the CPS recursor after its three CBV operands have been
computed. Its actual accumulator is a computation closure, so
earlier aborts remain absorbing without evaluating subsequent steps. -/
theorem recurHandles (source : List (PR 2)) (p : PR 2) (g : Nat → Nat) (readCode : Nat)
    {E : List Value} {ρ : Nat → Nat} {q n : Nat} {f z f' z' v : Value}
    {continuation : Value}
    (hf : VMatch readCode (codesAt source.length) f f')
    (hz : VMatch readCode (codesAt source.length) z z')
    (heF : E[ρ 0]?=some f') (heZ : E[ρ 1]?=some z')
    (heN : E[ρ 2]?=some (.num n))
    (hg : GoodPrefix p g q)
    (ih : SimIterate source p g readCode f 0 n z v) :
    CompHandles (Numeric.dispatch (combinedDispatcher source p)) p g
      ((Term.recur (.var 2) (ret (.var 1)) loopStep).rename ρ) E q continuation
      (VMatch readCode (codesAt source.length) v) := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let base := lambdaValue ((ret (.var 1)).rename ρ) E
  have hb : ∀ s (cont : Value), GoodPrefix p g s →
      ValueHandles op p g base s cont (VMatch readCode (codesAt source.length) z) := by
    intro s cont hgs
    apply valueHandlesFromEval (t:=(ret (.var 1)).rename ρ) (E:=E)
    · rw [retRename]
      exact .lam
    · exact retHandles (.var 1) E ρ s cont z' _ hgs hz (.var heZ)
  have heval : Stream.Eval op g ((Term.recur (.var 2) (ret (.var 1)) loopStep).rename ρ) E
      q (buildLoop E ρ base 0 n) q := by
    simp only [Term.rename]
    apply Stream.Eval.recur (.var heN)
    · change Stream.Eval op g ((ret (.var 1)).rename ρ) E q base q
      rw [retRename]; exact .lam
    · exact .lam
    · exact buildLoopIter op g E ρ base 0 n q
  exact valueHandlesOfEval heval (ih f' E ρ base hf heF hb q continuation hg)

theorem simRecur (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (readCode : Nat) {n z s e k a f v}
    (ihn : SimEval source p g readCode n e (.num k))
    (ihz : SimEval source p g readCode z e a)
    (ihs : SimEval source p g readCode s e f)
    (ihi : SimIterate source p g readCode f 0 k a v) :
    SimEval source p g readCode (.recur n z s) e v := by
  intro E ρ q cont he hg
  let C := codesAt source.length
  let T := translate readCode (readService C)
  change CompHandles _ _ _ ((bind (T n)
    (bind (T z).weaken (bind (T s).weaken.weaken (.recur (.var 2) (ret (.var 1)) loopStep)))).rename ρ)
    E q cont _
  apply bindHandles (R:=VMatch readCode C (.num k))
  · exact ihn _ _ _ _ (he.prefixTwo _ _) hg
  · intro k' r hk hg'
    cases hk with
    | num =>
      apply bindHandles (R:=VMatch readCode C a)
      · rw [Term.weaken,Term.rename_comp]
        apply ihz
        · intro i v hv
          exact he i v hv
        · exact hg'
      · intro a' u ha' hg''
        apply bindHandles (R:=VMatch readCode C f)
        · rw [Term.weaken,Term.weaken,Term.rename_comp,Term.rename_comp]
          apply ihs
          · intro i v hv
            exact he i v hv
          · exact hg''
        · intro f' w hf' hg'''
          exact recurHandles source p g readCode hf' ha' rfl rfl rfl hg''' ihi

end ParameterFreeReaders.CPS
namespace ParameterFreeReaders.CPS
open Aperture.Bridge RowRealizability

/-- Complete operational simulation of every addressed evaluation, including actual higher-order
closures, closed polymorphic interfaces and primitive recursion.
The actual accumulation loop is covered by mutual induction. -/
theorem evalChronological (source : List (PR 2)) (p : PR 2)
    (g : Nat → Nat) (readCode : Nat) {t e v}
    (h : RowRealizability.Eval (addressedOp source p g readCode) t e v) :
    SimEval source p g readCode t e v := by
  apply RowRealizability.Eval.rec
    (motive_1 := fun t e v _ => SimEval source p g readCode t e v)
    (motive_2 := fun f a v _ => SimApply source p g readCode f a v)
    (motive_3 := fun f i n z v _ => SimIterate source p g readCode f i n z v)
    _ _ _ _ _ _ _ _ _ _ _ h
  · intro i e v hv
    exact simVar source p g readCode hv
  · intro n e
    exact simNum source p g readCode n e
  · intro t e
    exact simLam source p g readCode t e
  · intro t e
    exact simGen source p g readCode t e
  · intro f x e vf va v hf hx ha ifun ix ia
    exact simApp source p g readCode ifun ix ia
  · intro t e b ρ v ht hb it ib
    exact simSpec source p g readCode it ib
  · intro n z s e k a f v hn hz hs hi in' iz is ii
    exact simRecur source p g readCode in' iz is ii
  · intro c t u e a b ht hu it iu
    exact simPrim source p g readCode it iu
  · intro t e a v hb ib
    exact simBeta source p g readCode ib
  · intro f i z
    exact simLoopZero source p g readCode f i z
  · intro f i n z a w v hf ha hi ifun ia ii
    exact simLoopSucc source p g readCode ifun ia ii

/-- A closed addressed reader which
returns any failing pair compiles to the actual first failure, with no
assumption about which failure was selected. -/
theorem chronologicalCorrect (source : List (PR 2)) (p : PR 2)
    (g : Nat → Nat) (readCode : Nat) (t : Term) (i : Nat)
    (hev : RowRealizability.Eval (addressedOp source p g readCode) t [] (.num i))
    (hb : test p (g (i+1)) (g i)≠1) :
    ∃ j r, FirstFailure p g j r ∧
      Stream.Eval (Numeric.dispatch (combinedDispatcher source p)) g
        (chronological (codesAt source.length) readCode t) [] 0 (.num j) r := by
  let C := codesAt source.length
  let op := Numeric.dispatch (combinedDispatcher source p)
  let k := lambdaValue (finalizeContinuation C) []
  have he : EnvMatch readCode C [] [] id := by intro i v h; simp at h
  have hg : GoodPrefix p g 0 := by intro j hj; omega
  have hsim := evalChronological source p g readCode hev [] id 0 k he hg
  rw [Term.rename_id] at hsim
  have wrap (j r : Nat) (h : RunComp op g (translate readCode (readService C) t) []
      (storeCode (streamPrefix g 0)) k 0 (.num j) r) :
      Stream.Eval op g (chronological C readCode t) [] 0 (.num j) r := by
    obtain ⟨c,f,hc,hf,hg⟩ := h
    exact .app (.app hc .num hf) .lam hg
  rcases hsim with ⟨j,r,hf,hr⟩|⟨v,s,hv,hs,_,hr⟩
  · exact ⟨j,r,hf,wrap j r hr⟩
  · cases hv with
    | num =>
      obtain ⟨f,j,r,hf,hk,hk'⟩ := finalizeCorrect source p g s i hs hb
      exact ⟨j,r,hf,wrap j r (hr _ _ _ _ hk hk')⟩

#print axioms evalChronological
#print axioms chronologicalCorrect

end ParameterFreeReaders.CPS
