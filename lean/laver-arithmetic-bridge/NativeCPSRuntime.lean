import NativeAnnotationErasure
import NativeTypedBuilders

/-! Compositional execution of the literal CPS terms, modulo type annotations.
No evaluation fact about the addressed source or the chronological oracle
is assumed by these generic continuation rules. -/
namespace NativeQuery.NativeCPSRuntime
open NativeLongAsk NativeLazyReceipt
open NativeStreamTrace NativeAnnotationErasure NativeTypedBuilders

def RunsTo (r : Nat → Nat) (i : Nat) (t : Term) (j : Nat) (u : Term) : Prop :=
  ∃ v, Trace r i t j v ∧ shape v = shape u

theorem RunsTo.refl (r : Nat → Nat) (i : Nat) (t : Term) :
    RunsTo r i t i t := ⟨t,.refl _ _,rfl⟩

theorem RunsTo.trans {r i t j u k w} (h : RunsTo r i t j u)
    (h' : RunsTo r j u k w) : RunsTo r i t k w := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨z,hz,ez⟩ := h'
  obtain ⟨x,hx,ex⟩ := shapeTrace hz _ ev
  exact ⟨x,traceTrans hv hx,ex.trans ez⟩

theorem RunsTo.congr {r i t j u t' u'} (h : RunsTo r i t j u)
    (ht : shape t' = shape t) (hu : shape u = shape u') : RunsTo r i t' j u' := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨x,hx,ex⟩ := shapeTrace hv _ ht
  exact ⟨x,hx,ex.trans (ev.trans hu)⟩

theorem RunsTo.ofSilent {r i t u} (h : Silent t u) : RunsTo r i t i u :=
  ⟨u,fromSilent h,rfl⟩

theorem RunsTo.appL {r i t j u} (h : RunsTo r i t j u) (a : Term) :
    RunsTo r i (.app t a) j (.app u a) := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,appLeft hv a,by simp [shape,ev]⟩

theorem RunsTo.appR {r i t j u} (h : RunsTo r i t j u) (a : Term) (ha : Value a) :
    RunsTo r i (.app a t) j (.app a u) := by
  obtain ⟨v,hv,ev⟩ := h
  exact ⟨_,appRight a ha hv,by simp [shape,ev]⟩

def applyC (m s k : Term) : Term := .app (.app m s) k

/-- A state invariant and an early terminal failure are parameters.
On success control really reaches the supplied continuation, with
a native value and a new state; on failure that continuation is bypassed. -/
def Executes (r : Nat → Nat) (S : Nat → Term → Prop)
    (F : Nat → Term → Prop) (R : Term → Prop) (m : Term) : Prop :=
  ∀ i s k, Value s → Value k → S i s →
    ∃ j, (∃ v s', Value v ∧ Value s' ∧ R v ∧ S j s' ∧
      RunsTo r i (applyC m s k) j (applyC k v s')) ∨
      ∃ u, F j u ∧ RunsTo r i (applyC m s k) j u

theorem Executes.congr {r S F R m m'} (h : Executes r S F R m)
    (he : shape m' = shape m) : Executes r S F R m' := by
  intro i s k hs hk hS
  obtain ⟨j,hj⟩ := h i s k hs hk hS
  refine ⟨j,?_⟩
  rcases hj with ⟨v,s',hv,hs',hr,hS',ht⟩ | ⟨u,hu,ht⟩
  · exact .inl ⟨v,s',hv,hs',hr,hS',ht.congr (by simp [applyC,shape,he]) rfl⟩
  · exact .inr ⟨u,hu,ht.congr (by simp [applyC,shape,he]) rfl⟩

/-- Sequential composition with an arbitrary actual private dispatcher.
The only premise about that dispatcher is its operational beta trace
for values delivered by the first computation. -/
theorem sequence {r S F R T m f c}
    (hm : Executes r S F R m)
    (hf : ∀ v, Value v → R v → Executes r S F T (.app f v))
    (hc : ∀ k, Value k → ∃ k', Value k' ∧
      (∀ i v s, Value v → Value s →
        RunsTo r i (applyC k' v s) i (applyC (.app f v) s k)) ∧
      (∀ i s, Value s → RunsTo r i (applyC c s k) i (applyC m s k'))) :
    Executes r S F T c := by
  intro i s k hs hk hsi
  obtain ⟨k',hk',hd,hc'⟩ := hc k hk
  have ht := hc' i s hs
  obtain ⟨j,hj⟩ := hm i s k' hs hk' hsi
  rcases hj with ⟨v,s',hv,hs',hr,hS',hj⟩ | ⟨u,hu,hj⟩
  · have h := ht.trans (hj.trans (hd j v s' hv hs'))
    obtain ⟨l,hl⟩ := hf v hv hr j s' k hs' hk hS'
    refine ⟨l,?_⟩
    rcases hl with ⟨v',s'',hv',hs'',hr',hS'',hl⟩ | ⟨u,hu,hl⟩
    · exact .inl ⟨v',s'',hv',hs'',hr',hS'',h.trans hl⟩
    · exact .inr ⟨u,hu,h.trans hl⟩
  · exact ⟨j,.inr ⟨u,hu,ht.trans hj⟩⟩

theorem shapeSubRen (t : Shape) (r : Nat → Nat) (s : Nat → Shape) :
    (t.ren r).sub s = t.sub (s ∘ r) := by
  induction t generalizing r s <;> simp only [Shape.ren,Shape.sub,Function.comp_apply, *]
  case lam b ih =>
    congr
    funext n; cases n <;> rfl

theorem shapeRenId (t : Shape) : t.ren id = t := by
  induction t <;> simp [Shape.ren, *]
  case lam b ih =>
    have e : upRen id = id := by funext n; cases n <;> rfl
    simp [e,ih]

theorem shapeSubId (t : Shape) : t.sub Shape.var = t := by
  induction t <;> simp [Shape.sub, *]
  case lam b ih =>
    have e : Shape.upSub Shape.var = Shape.var := by funext n; cases n <;> rfl
    simp [e,ih]

theorem shapePlugWeak (t a : Term) :
    shape ((t.ren (·+1)).plug a) = shape t := by
  unfold Term.plug
  rw [shapeSub,shapeRen,shapeSubRen]
  change (shape t).sub Shape.var = shape t
  exact shapeSubId _

def etaRaw (v : Term) : Term :=
  .lam CN (.lam CN (.app (.app (.var 0) ((v.ren (·+1)).ren (·+1))) (.var 1)))

/-- Literal eta dispatches the value computation, preserving the saved state.
The value computation can be a private numeral calculation, not just a value. -/
theorem etaDispatch {r : Nat → Nat} {i v w s k : _}
    (hv : RunsTo r i v i w) (_hw : Value w) (hs : Value s) (hk : Value k) :
    RunsTo r i (applyC (etaRaw v) s k) i (applyC k w s) := by
  let b := Term.lam CN (.app (.app (.var 0) ((v.ren (·+1)).ren (·+1))) (.var 1))
  have h₁ : RunsTo r i (applyC (etaRaw v) s k) i (.app (b.plug s) k) :=
    ⟨_,appLeft (betaTrace hs) k,rfl⟩
  have h₂ : shape (b.plug s) =
      shape (.lam CN (.app (.app (.var 0) (v.ren (·+1))) (s.ren (·+1)))) := by
    simp only [b,Term.plug,shapeSub,shape,Shape.sub,shapeRen,shapeSubRen]
    congr 5
    rw [←shapeSubId ((shape v).ren (·+1)),shapeSubRen]
    rfl
  have h₃ : RunsTo r i (.app (b.plug s) k) i (applyC k v s) := by
    let b' := Term.app (.app (.var 0) (v.ren (·+1))) (s.ren (·+1))
    refine (show RunsTo r i (.app (.lam CN b') k) i (b'.plug k) from
      ⟨_,betaTrace hk,rfl⟩).congr (by simp [shape,h₂,b']) ?_
    simp only [b',Term.plug,Term.sub,shape,applyC]
    rw [←shapePlugWeak v k,←shapePlugWeak s k]
    rfl
  exact h₁.trans (h₃.trans ((hv.appR k hk).appL s))

theorem shapeRenRen (t : Shape) (r s : Nat → Nat) :
    (t.ren r).ren s = t.ren (s ∘ r) := by
  induction t generalizing r s <;> simp only [Shape.ren,Function.comp_apply, *]
  case lam b ih =>
    congr
    funext n; cases n <;> rfl

theorem shapeRenSub (t : Shape) (s : Nat → Shape) (r : Nat → Nat) :
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  induction t generalizing s r <;> simp only [Shape.ren,Shape.sub, *]
  case lam b ih =>
    congr
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Shape.upSub,shapeRenRen]
      rfl

theorem shapeSubSub (t : Shape) (s r : Nat → Shape) :
    (t.sub r).sub s = t.sub (fun i => (r i).sub s) := by
  induction t generalizing r s <;> simp only [Shape.sub, *]
  case lam b ih =>
    congr
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Shape.upSub,shapeSubRen,shapeRenSub]
      rfl

def doublePlug (x y : Term) : Nat → Shape
  | 0 => shape y
  | 1 => shape x
  | n+2 => .var n

theorem doubleBeta {r : Nat → Nat} {i : Nat} {a b : Ty} {t x y : Term}
    (hx : Value x) (hy : Value y) :
    ∃ u, RunsTo r i (applyC (.lam a (.lam b t)) x y) i u ∧
      shape u = (shape t).sub (doublePlug x y) := by
  let v := (Term.lam b t).plug x
  have hv : Value v := .lam _ _
  let w := (t.sub (Term.upSub (fun | 0 => x | n+1 => .var n))).plug y
  refine ⟨w,?_,?_⟩
  · exact ⟨_,traceTrans (appLeft (betaTrace hx) y) (betaTrace hy),rfl⟩
  · simp only [w,Term.plug,shapeSub,shapeSubSub]
    congr
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        simp only [Function.comp_apply,Term.upSub,shapeRen,shapeSubRen,doublePlug]
        exact shapeSubId _
      | succ n => rfl

def kRaw (f k : Term) : Term :=
  .lam CN (.lam CN (.app (.app (.app ((f.ren (·+1)).ren (·+1)) (.var 1))
    (.var 0)) ((k.ren (·+1)).ren (·+1))))

def bindRaw (m f : Term) : Term :=
  .lam CN (.lam CN (.app (.app ((m.ren (·+1)).ren (·+1)) (.var 1))
    (kRaw ((f.ren (·+1)).ren (·+1)) (.var 0))))

theorem kDispatch {r : Nat → Nat} {i : Nat} {f k v s : Term}
    (hv : Value v) (hs : Value s) :
    RunsTo r i (applyC (kRaw f k) v s) i (applyC (.app f v) s k) := by
  obtain ⟨u,hu,eu⟩ := doubleBeta (r:=r) (i:=i) (a:=CN) (b:=CN)
    (t:=.app (.app (.app ((f.ren (·+1)).ren (·+1)) (.var 1))
    (.var 0)) ((k.ren (·+1)).ren (·+1))) hv hs
  obtain ⟨w,hw,ew⟩ := hu
  refine ⟨w,hw,?_⟩
  rw [ew,eu]
  simp only [shape,shapeRen,Shape.sub,shapeSubRen,applyC,doublePlug]
  rw [show ((doublePlug v s ∘ (·+1)) ∘ (·+1)) = Shape.var from rfl]
  simp [shapeSubId]

theorem bindDispatch {r : Nat → Nat} {i : Nat} {m f s k : Term}
    (hs : Value s) (hk : Value k) :
    RunsTo r i (applyC (bindRaw m f) s k) i (applyC m s (kRaw f k)) := by
  obtain ⟨u,hu,eu⟩ := doubleBeta (r:=r) (i:=i) (a:=CN) (b:=CN)
    (t:=.app (.app ((m.ren (·+1)).ren (·+1)) (.var 1))
    (kRaw ((f.ren (·+1)).ren (·+1)) (.var 0))) hs hk
  obtain ⟨w,hw,ew⟩ := hu
  refine ⟨w,hw,?_⟩
  rw [ew,eu]
  simp only [kRaw,shape,shapeRen,Shape.sub,shapeSubRen,applyC,doublePlug,Shape.ren]
  rw [show ((doublePlug s k ∘ (·+1)) ∘ (·+1)) = Shape.var from rfl,shapeSubId]
  congr 6
  · rw [←shapeSubId (((shape f).ren (·+1)).ren (·+1)),shapeSubRen,shapeSubRen]
    rfl

theorem bindExecutes {r S F R T m f}
    (hm : Executes r S F R m)
    (hf : ∀ v, Value v → R v → Executes r S F T (.app f v)) :
    Executes r S F T (bindRaw m f) := by
  apply sequence hm hf
  intro k hk
  exact ⟨kRaw f k,.lam _ _,fun _ _ _ hv hs => kDispatch hv hs,
    fun _ _ hs => bindDispatch hs hk⟩

theorem etaShape {g κ Γ a} (v : Tm g κ Γ a) (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy
    (g+2) (NativeQuery.AddressedTypeTranslation.context g κ) a 0) :
    shape (eta v ha).term = shape (etaRaw v.term) := rfl

theorem bindShape {g κ Γ a b} (m : Tm g κ Γ (NativeQuery.AddressedTypeTranslation.M a))
    (f : Tm g κ Γ (.arr a (NativeQuery.AddressedTypeTranslation.M b)))
    (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) a 0)
    (hb : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) b 0) :
    shape (bind m f ha hb).term = shape (bindRaw m.term f.term) := rfl

/-- A pending continuation argument has only private work left before it
becomes a value satisfying the state or result invariant. -/
def Pending (P : Term → Prop) (t : Term) : Prop :=
  ∃ v, Silent t v ∧ Value v ∧ P v

def PendingExec (r : Nat → Nat) (S : Nat → Term → Prop)
    (F : Nat → Term → Prop) (R : Term → Prop) (m : Term) : Prop :=
  ∀ i s k, Value s → Value k → S i s →
    ∃ j, (∃ v s', Pending R v ∧ Pending (S j) s' ∧
      RunsTo r i (applyC m s k) j (applyC k v s')) ∨
      ∃ u, F j u ∧ RunsTo r i (applyC m s k) j u

theorem Pending.introValue {P v} (hv : Value v) (h : P v) : Pending P v :=
  ⟨v,.refl _,hv,h⟩

theorem Executes.pending {r S F R m} (h : Executes r S F R m) :
    PendingExec r S F R m := by
  intro i s k hs hk hS
  obtain ⟨j,hj⟩ := h i s k hs hk hS
  refine ⟨j,?_⟩
  rcases hj with ⟨v,s',hv,hs',hr,hS',ht⟩ | h
  · exact .inl ⟨v,s',.introValue hv hr,.introValue hs' hS',ht⟩
  · exact .inr h

theorem pendingBeta {r : Nat → Nat} {i : Nat} {a b : Ty} {t x y v w : Term}
    (hx : Silent x v) (hv : Value v) (hy : Silent y w) (hw : Value w) :
    ∃ u, RunsTo r i (applyC (.lam a (.lam b t)) x y) i u ∧
      shape u = (shape t).sub (doublePlug v w) := by
  let u := (Term.lam b t).plug v
  let z := t.sub (Term.upSub (fun | 0 => v | n+1 => .var n))
  have hu : Value u := .lam _ _
  have h₁ := appLeft (appRight (Term.lam a (.lam b t)) (.lam _ _) (fromSilent (r:=r) (i:=i) hx)) y
  have h₂ := appLeft (betaTrace (r:=r) (i:=i) (a:=a) (b:=.lam b t) hv) y
  have h₃ := appRight u hu (fromSilent (r:=r) (i:=i) hy)
  have h₄ := betaTrace (r:=r) (i:=i) (a:=b) (b:=z) hw
  have he : shape (z.plug w) = (shape t).sub (doublePlug v w) := by
    simp only [z,Term.plug,shapeSub,shapeSubSub]
    congr
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        simp only [Function.comp_apply,Term.upSub,shapeRen,shapeSubRen,doublePlug]
        exact shapeSubId _
      | succ n => rfl
  exact ⟨_,⟨_,traceTrans h₁ (traceTrans h₂ (traceTrans h₃ h₄)),rfl⟩,he⟩

theorem kDispatchPending {r : Nat → Nat} {i : Nat} {f k v s v' s' : Term}
    (hv : Silent v v') (hV : Value v') (hs : Silent s s') (hS : Value s') :
    RunsTo r i (applyC (kRaw f k) v s) i (applyC (.app f v') s' k) := by
  obtain ⟨u,hu,eu⟩ := pendingBeta (r:=r) (i:=i) (a:=CN) (b:=CN)
    (t:=.app (.app (.app ((f.ren (·+1)).ren (·+1)) (.var 1))
    (.var 0)) ((k.ren (·+1)).ren (·+1))) hv hV hs hS
  obtain ⟨w,hw,ew⟩ := hu
  refine ⟨w,hw,?_⟩
  rw [ew,eu]
  simp only [shape,shapeRen,Shape.sub,shapeSubRen,applyC,doublePlug]
  rw [show ((doublePlug v' s' ∘ (·+1)) ∘ (·+1)) = Shape.var from rfl]
  simp [shapeSubId]

theorem pendingBind {r S F R T m f}
    (hm : PendingExec r S F R m)
    (hf : ∀ v, Value v → R v → PendingExec r S F T (.app f v)) :
    PendingExec r S F T (bindRaw m f) := by
  intro i s k hs hk hsi
  have ht := bindDispatch (r:=r) (i:=i) (m:=m) (f:=f) hs hk
  obtain ⟨j,hj⟩ := hm i s (kRaw f k) hs (.lam _ _) hsi
  rcases hj with ⟨v,s',⟨v',hv,hV,hR⟩,⟨s'',hss,hS,hS'⟩,hj⟩ | ⟨u,hu,hj⟩
  · have h := ht.trans (hj.trans (kDispatchPending hv hV hss hS))
    obtain ⟨l,hl⟩ := hf v' hV hR j s'' k hS hk hS'
    refine ⟨l,?_⟩
    rcases hl with ⟨w,z,hw,hz,hl⟩ | ⟨u,hu,hl⟩
    · exact .inl ⟨w,z,hw,hz,h.trans hl⟩
    · exact .inr ⟨u,hu,h.trans hl⟩
  · exact ⟨j,.inr ⟨u,hu,ht.trans hj⟩⟩

#print axioms pendingBind
#print axioms bindDispatch
#print axioms bindExecutes
#print axioms etaShape
#print axioms bindShape
#print axioms doubleBeta
#print axioms kDispatch
#print axioms etaDispatch
#print axioms RunsTo.trans
#print axioms Executes.congr
#print axioms sequence
end NativeQuery.NativeCPSRuntime
