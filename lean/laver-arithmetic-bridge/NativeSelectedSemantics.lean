import NativePrimitiveRecursion
import NativeAnnotationErasure
import NativeSubstitutionLaws

/-! Selected private reductions and an observational Church-numeral
interpretation. No normalization under a lambda or type abstraction
is used. In particular this is not syntactic equality of computed
Church numeral values. -/
namespace NativeQuery.NativeSelectedSemantics
open NativeLongAsk NativeLazyReceipt
open NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders

theorem silentTrans {a b c : Term} (h : Silent a b) (k : Silent b c) : Silent a c := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

theorem silentAppL {a b : Term} (h : Silent a b) (x : Term) :
    Silent (.app a x) (.app b x) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.appL e) ih

theorem silentAppR {a b : Term} (h : Silent a b) {f : Term} (v : Value f) :
    Silent (.app f a) (.app f b) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.appR v e) ih

theorem silentSpec {a b : Term} (h : Silent a b) (A : Ty) :
    Silent (.spec a A) (.spec b A) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.spec e) ih

theorem silentBeta (a : Ty) (b : Term) {x : Term} (vx : Value x) :
    Silent (.app (.lam a b) x) (b.plug x) := .step (.beta vx) (.refl _)

theorem silentTypeBeta (k : Kind) (b : Term) (a : Ty) :
    Silent (.spec (.gen k b) a) (b.tyPlug a) := .step (.typeBeta k b a) (.refl _)

theorem termSubRen (t : Term) (r : Nat→Nat) (s : Nat→Term) :
    (t.ren r).sub s=t.sub (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | lam a b ih =>
    simp only [Term.ren,Term.sub,ih]
    congr 1
    apply congrArg (fun e => b.sub e)
    funext i
    cases i <;> rfl
  | app a b ihA ihB => simp [Term.ren,Term.sub,ihA,ihB]
  | gen k b ih => simp [Term.ren,Term.sub,ih]
  | spec a b ih => simp [Term.ren,Term.sub,ih]
  | ask b ih => simp [Term.ren,Term.sub,ih]

theorem termSubId (t : Term) : t.sub Term.var=t := by
  induction t with
  | var => rfl
  | lam a b ih =>
    have e : Term.upSub Term.var=Term.var := by
      funext i; cases i <;> rfl
    simp [Term.sub,e,ih]
  | app a b ihA ihB => simp [Term.sub,ihA,ihB]
  | gen k b ih => simpa [Term.sub,Term.tyRen] using congrArg (Term.gen k) ih
  | spec a b ih => simp [Term.sub,ih]
  | ask b ih => simp [Term.sub,ih]

theorem plugLift (t x : Term) : (t.ren (·+1)).plug x=t := by
  unfold Term.plug
  rw [termSubRen]
  exact termSubId t

def iterTerm (f x : Term) : Nat→Term
  | 0=>x
  | n+1=>.app f (iterTerm f x n)

theorem iterBodySub (n : Nat) (s : Nat→Term) :
    (NativeLongAsk.iterateBody n).sub s=iterTerm (s 1) (s 0) n := by
  induction n <;> simp [NativeLongAsk.iterateBody,Term.sub,iterTerm, *]

theorem iterBodyTySub (n : Nat) (s : Nat→Ty) :
    (NativeLongAsk.iterateBody n).tySub s=NativeLongAsk.iterateBody n := by
  induction n <;> simp [NativeLongAsk.iterateBody,Term.tySub, *]

theorem iterTermSub (f x : Term) (n : Nat) (s : Nat→Term) :
    (iterTerm f x n).sub s=iterTerm (f.sub s) (x.sub s) n := by
  induction n <;> simp [iterTerm,Term.sub, *]

theorem iterTermPlug (f x y : Term) (n : Nat) :
    (iterTerm f x n).plug y=iterTerm (f.plug y) (x.plug y) n :=
  iterTermSub f x n _

theorem canonicalNumeralUnroll (n : Nat) (A : Ty) {f x : Term}
    (vf : Value f) (vx : Value x) :
    Silent (.app (.app (.spec (NativeLongAsk.numeral n) A) f) x) (iterTerm f x n) := by
  have h1 : Silent (.spec (NativeLongAsk.numeral n) A)
      (.lam (.arr A A) (.lam A (NativeLongAsk.iterateBody n))) := by
    unfold NativeLongAsk.numeral
    have h := silentTypeBeta .star
      (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (NativeLongAsk.iterateBody n))) A
    simpa [Term.tyPlug,Term.tySub,Ty.sub,Ty.upSub,iterBodyTySub] using h
  have h2 : Silent (.app (.lam (.arr A A) (.lam A (NativeLongAsk.iterateBody n))) f)
      (.lam A (iterTerm (f.ren (·+1)) (.var 0) n)) := by
    have h := silentBeta (.arr A A) (.lam A (NativeLongAsk.iterateBody n)) vf
    simpa [Term.plug,Term.sub,Term.upSub,iterBodySub] using h
  have h3 : Silent (.app (.lam A (iterTerm (f.ren (·+1)) (.var 0) n)) x) (iterTerm f x n) := by
    have h := silentBeta A (iterTerm (f.ren (·+1)) (.var 0) n) vx
    rw [iterTermPlug,plugLift] at h
    exact h
  exact silentTrans (silentAppL (silentAppL h1 f) x) (silentTrans (silentAppL h2 x) h3)

/-- The ordinary CBV iteration relation, built only from selected
private steps between actual values. The function may itself be an
arbitrary typed term value. -/
inductive ValueIteration (f : Term) : Nat → Term → Term → Prop where
  | zero (x : Term) : Value x → ValueIteration f 0 x x
  | succ {n x z y} : ValueIteration f n x z → Silent (.app f z) y → Value y →
    ValueIteration f (n+1) x y

theorem iterationValue {f n x y} (h : ValueIteration f n x y) : Value y := by
  cases h with
  | zero _ v => exact v
  | succ _ _ v => exact v

theorem iterationSilent {f n x y} (vf : Value f) (h : ValueIteration f n x y) :
    Silent (iterTerm f x n) y := by
  induction h with
  | zero => exact .refl _
  | succ h e vy ih => exact silentTrans (silentAppR ih vf) e

/-- Observational representation of a Church numeral. Computed values
are allowed to have noncanonical bodies; only the behavior when
applied to a terminating iteration is specified. -/
def NumValue (n : Nat) (v : Term) : Prop :=
  Value v ∧ ∀ A f x y, Value f → Value x → ValueIteration f n x y →
    Silent (.app (.app (.spec v A) f) x) y

def NumRep (n : Nat) (t : Term) : Prop :=
  ∃ v, Silent t v ∧ NumValue n v

theorem canonicalNumValue (n : Nat) : NumValue n (NativeLongAsk.numeral n) := by
  refine ⟨.gen _ _,?_⟩
  intro A f x y vf vx h
  exact silentTrans (canonicalNumeralUnroll n A vf vx) (iterationSilent vf h)

theorem canonicalNumRep (n : Nat) : NumRep n (NativeLongAsk.numeral n) :=
  ⟨_,.refl _,canonicalNumValue n⟩



theorem termTySubRen (t : Term) (r : Nat→Nat) (s : Nat→Ty) :
    (t.tyRen r).tySub s=t.tySub (fun i=>s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | lam a b ih => simp [Term.tyRen,Term.tySub,Ty.sub_ren,ih]
  | app a b ihA ihB => simp [Term.tyRen,Term.tySub,ihA,ihB]
  | gen k b ih =>
    simp only [Term.tyRen,Term.tySub,ih]
    congr 1
    apply congrArg (fun e=>b.tySub e)
    funext i
    cases i <;> rfl
  | spec a b ih => simp [Term.tyRen,Term.tySub,Ty.sub_ren,ih]
  | ask b ih => simp [Term.tyRen,Term.tySub,ih]

theorem termTySubId (t : Term) : t.tySub Ty.var=t := by
  induction t with
  | var => rfl
  | lam a b ih => simp [Term.tySub,Ty.sub_id,ih]
  | app a b ihA ihB => simp [Term.tySub,ihA,ihB]
  | gen k b ih =>
    have e : Ty.upSub Ty.var=Ty.var := by funext i; cases i <;> rfl
    simp [Term.tySub,e,ih]
  | spec a b ih => simp [Term.tySub,Ty.sub_id,ih]
  | ask b ih => simp [Term.tySub,ih]

theorem tyPlugLift (t : Term) (A : Ty) : (t.tyRen (·+1)).tyPlug A=t := by
  unfold Term.tyPlug
  rw [termTySubRen]
  exact termTySubId t

theorem termRenTySub (t : Term) (r : Nat→Nat) (s : Nat→Ty) :
    (t.ren r).tySub s=(t.tySub s).ren r := by
  induction t generalizing r s <;> simp [Term.ren,Term.tySub, *]

theorem termRenSubVars (t : Term) (r : Nat→Nat) :
    t.sub (fun i=>.var (r i))=t.ren r := by
  induction t generalizing r with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,Term.ren]
    congr 1
    have e : Term.upSub (fun i=>Term.var (r i)) = fun i=>Term.var (upRen r i) := by
      funext i; cases i <;> rfl
    rw [e,ih]
  | app a b ihA ihB => simp [Term.sub,Term.ren,ihA,ihB]
  | gen k b ih => simp [Term.sub,Term.ren,Term.tyRen,ih]
  | spec a b ih => simp [Term.sub,Term.ren,ih]
  | ask b ih => simp [Term.sub,Term.ren,ih]

theorem twiceLiftUnder (t f : Term) :
    ((t.ren (·+1)).ren (·+1)).sub (Term.upSub (fun |0=>f | n+1=>.var n)) =
      t.ren (·+1) := by
  rw [termSubRen,termSubRen]
  exact termRenSubVars t (·+1)

theorem tyPlugTwiceLift (t : Term) (A : Ty) :
    (((t.tyRen (·+1)).ren (·+1)).ren (·+1)).tyPlug A =
      (t.ren (·+1)).ren (·+1) := by
  unfold Term.tyPlug
  rw [termRenTySub,termRenTySub,←Term.tyPlug,tyPlugLift]

theorem numeralBuilderTerm {g κ Γ} (n : Nat) :
    (NativeQuery.NativeChurchBuilders.numeral (g:=g) (κ:=κ) (Γ:=Γ) n).term =
      NativeLongAsk.numeral n := by
  have h : ∀ Γ' (m : Nat), (iterBody g κ Γ' m).term = NativeLongAsk.iterateBody m := by
    intro Γ' m
    induction m with
    | zero => rfl
    | succ m ih => change Term.app (.var 1) (iterBody g κ Γ' m).term = _
                   rw [ih]; rfl
  change Term.gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
    (iterBody g κ (Γ.map (fun a : Ty=>a.ren (·+1))) n).term))=_
  rw [h]; rfl

theorem succNumTerm {g κ Γ} (t : Tm g κ Γ CN) :
    (succNum t).term =
      .gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
        (.app (.var 1) (.app (.app (.spec (((t.term.tyRen (·+1)).ren (·+1)).ren (·+1)) (.var 0))
          (.var 1)) (.var 0))))) := rfl

theorem numEliminate {n : Nat} {t : Term} (h : NumRep n t) (A : Ty)
    {f x y : Term} (vf : Value f) (vx : Value x) (iter : ValueIteration f n x y) :
    Silent (.app (.app (.spec t A) f) x) y := by
  obtain ⟨v,hv,hr⟩ := h
  exact silentTrans (silentAppL (silentAppL (silentSpec hv A) f) x)
    (hr.2 A f x y vf vx iter)

def rawSucc (t : Term) : Term :=
  .gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
    (.app (.var 1) (.app (.app (.spec (((t.tyRen (·+1)).ren (·+1)).ren (·+1)) (.var 0))
      (.var 1)) (.var 0)))))

theorem rawSuccUnroll (t : Term) (A : Ty) {f x : Term}
    (vf : Value f) (vx : Value x) :
    Silent (.app (.app (.spec (rawSucc t) A) f) x)
      (.app f (.app (.app (.spec t A) f) x)) := by
  unfold rawSucc
  let b := Term.app (.var 1) (.app (.app (.spec (((t.tyRen (·+1)).ren (·+1)).ren (·+1)) (.var 0))
    (.var 1)) (.var 0))
  let b' := Term.app (.var 1) (.app (.app (.spec ((t.ren (·+1)).ren (·+1)) A)
    (.var 1)) (.var 0))
  have h1 : Silent (.spec (.gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) b))) A)
      (.lam (.arr A A) (.lam A b')) := by
    have h := silentTypeBeta .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) b)) A
    change Silent _ (.lam (.arr A A) (.lam A (b.tyPlug A))) at h
    have e : b.tyPlug A=b' := by
      unfold b b' Term.tyPlug
      simp only [Term.tySub,Ty.sub]
      exact congrArg (fun u=>Term.app (.var 1) (.app (.app (.spec u A) (.var 1)) (.var 0)))
        (tyPlugTwiceLift t A)
    rw [e] at h
    exact h
  let b'' := Term.app (f.ren (·+1)) (.app (.app (.spec (t.ren (·+1)) A)
    (f.ren (·+1))) (.var 0))
  have h2 : Silent (.app (.lam (.arr A A) (.lam A b')) f) (.lam A b'') := by
    have h := silentBeta (.arr A A) (.lam A b') vf
    change Silent _ (.lam A (b'.sub (Term.upSub (fun |0=>f | n+1=>.var n)))) at h
    have e : b'.sub (Term.upSub (fun |0=>f | n+1=>.var n))=b'' := by
      unfold b' b''
      simp only [Term.sub,Term.upSub,twiceLiftUnder]
    rw [e] at h
    exact h
  have h3 : Silent (.app (.lam A b'') x)
      (.app f (.app (.app (.spec t A) f) x)) := by
    have h := silentBeta A b'' vx
    have e : b''.plug x = .app f (.app (.app (.spec t A) f) x) := by
      unfold b''
      change Term.app ((f.ren (·+1)).plug x) (.app (.app (.spec ((t.ren (·+1)).plug x) A)
        ((f.ren (·+1)).plug x)) x) = _
      rw [plugLift,plugLift]
    rw [e] at h
    exact h
  exact silentTrans (silentAppL (silentAppL h1 f) x) (silentTrans (silentAppL h2 x) h3)


theorem rawSuccRep (t : Term) {n : Nat} (h : NumRep n t) :
    NumRep (n+1) (rawSucc t) := by
  refine ⟨_,.refl _,?_⟩
  constructor
  · unfold rawSucc; exact .gen _ _
  · intro A f x y vf vx it
    cases it with
    | succ a k vy =>
      exact silentTrans (rawSuccUnroll t A vf vx)
        (silentTrans (silentAppR (numEliminate h A vf vx a) vf) k)




theorem succUnroll {g κ Γ} (t : Tm g κ Γ CN) (A : Ty) {f x : Term}
    (vf : Value f) (vx : Value x) :
    Silent (.app (.app (.spec (succNum t).term A) f) x)
      (.app f (.app (.app (.spec t.term A) f) x)) :=
  rawSuccUnroll t.term A vf vx

theorem succNumRep {g κ Γ} (t : Tm g κ Γ CN) {n : Nat} (h : NumRep n t.term) :
    NumRep (n+1) (succNum t).term :=
  rawSuccRep t.term h

theorem silentValueSelf {t u : Term} (h : Silent t u) (v : Value t) : t=u := by
  cases h with
  | refl => rfl
  | step e _ =>
    cases v <;> cases e

/-- Invert a genuine selected application evaluation ending at a value.
Both private function/argument evaluations occur before the beta step. -/
theorem silentAppToValue {t u : Term} (h : Silent t u) (vu : Value u) :
    ∀ f x, t=Term.app f x →
      ∃ a b v, Silent f (.lam a b) ∧ Silent x v ∧ Value v ∧ Silent (b.plug v) u := by
  induction h with
  | refl t =>
    intro f x e
    subst t
    cases vu
  | step e tail ih =>
    intro f x eq
    subst_vars
    cases e with
    | beta v => exact ⟨_,_,_,.refl _,.refl _,v,tail⟩
    | appL e =>
      obtain ⟨a,b,v,hf,hx,vv,hr⟩ := ih vu _ _ rfl
      exact ⟨a,b,v,.step e hf,hx,vv,hr⟩
    | appR vf e =>
      obtain ⟨a,b,v,hf,hx,vv,hr⟩ := ih vu _ _ rfl
      exact ⟨a,b,v,hf,.step e hx,vv,hr⟩

theorem replayArg {f a b y : Term} (h : Silent (.app f b) y) (vy : Value y)
    (ha : Silent a b) (vb : Value b) : Silent (.app f a) y := by
  obtain ⟨A,k,u,hf,hb,vu,hr⟩ := silentAppToValue h vy _ _ rfl
  have eq := silentValueSelf hb vb
  subst u
  exact silentTrans (silentAppL hf a)
    (silentTrans (silentAppR ha (.lam A k))
      (silentTrans (silentBeta A k vb) hr))

theorem numEliminateTerms {n : Nat} {t : Term} (h : NumRep n t) (A : Ty)
    {f f' x x' y : Term} (hf : Silent f f') (vf : Value f')
    (hx : Silent x x') (vx : Value x') (iter : ValueIteration f' n x' y) :
    Silent (.app (.app (.spec t A) f) x) y := by
  have vy := iterationValue iter
  have run := numEliminate h A vf vx iter
  obtain ⟨B,b,v,hfun,harg,vv,hr⟩ := silentAppToValue run vy _ _ rfl
  have hfun' := replayArg hfun (.lam B b) hf vf
  have eq := silentValueSelf harg vx
  subst v
  exact silentTrans (silentAppL hfun' x)
    (silentTrans (silentAppR hx (.lam B b))
      (silentTrans (silentBeta B b vx) hr))


def pairFstTerm (a b : Ty) (p : Term) : Term :=
  .app (.spec p a) (.lam a (.lam b (.var 1)))

def pairSndTerm (a b : Ty) (p : Term) : Term :=
  .app (.spec p b) (.lam a (.lam b (.var 0)))

theorem mkPairTerm {g κ Γ a b} (x : Tm g κ Γ a) (y : Tm g κ Γ b)
    (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) a 0)
    (hb : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) b 0) :
    (mkPair x y ha hb).term =
      .gen .star (.lam (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) (.var 0)))
        (.app (.app (.var 0) ((x.term.tyRen (·+1)).ren (·+1))) ((y.term.tyRen (·+1)).ren (·+1)))) :=
  rfl


theorem tmCastTerm {g κ Γ a b} (e : a=b) (x : Tm g κ Γ a) :
    (cast (congrArg (Tm g κ Γ) e) x).term=x.term := by
  cases e
  rfl

theorem fstTerm {g κ Γ a b} (p : Tm g κ Γ (PairType a b))
    (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) a 0)
    (hb : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) b 0) :
    (fst p ha hb).term=pairFstTerm a b p.term := by
  let x := Tm.spec 0 p a ha
  let e := pairPlug a b a
  exact congrArg (fun u=>Term.app u (.lam a (.lam b (.var 1)))) (tmCastTerm e x)

theorem sndTerm {g κ Γ a b} (p : Tm g κ Γ (PairType a b))
    (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) a 0)
    (hb : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) b 0) :
    (snd p ha hb).term=pairSndTerm a b p.term := by
  let x := Tm.spec 0 p b hb
  let e := pairPlug a b b
  exact congrArg (fun u=>Term.app u (.lam a (.lam b (.var 0)))) (tmCastTerm e x)

theorem tyPlugSingleLift (t : Term) (A : Ty) :
    ((t.tyRen (·+1)).ren (·+1)).tyPlug A = t.ren (·+1) := by
  unfold Term.tyPlug
  rw [termRenTySub,←Term.tyPlug,tyPlugLift]

def rawPair (a b : Ty) (x y : Term) : Term :=
  .gen .star (.lam (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) (.var 0)))
    (.app (.app (.var 0) ((x.tyRen (·+1)).ren (·+1))) ((y.tyRen (·+1)).ren (·+1))))

theorem rawPairUnroll (a b : Ty) (x y : Term) (A : Ty) {f : Term} (vf : Value f) :
    Silent (.app (.spec (rawPair a b x y) A) f) (.app (.app f x) y) := by
  unfold rawPair
  let t := Term.app (.app (.var 0) ((x.tyRen (·+1)).ren (·+1))) ((y.tyRen (·+1)).ren (·+1))
  let t' := Term.app (.app (.var 0) (x.ren (·+1))) (y.ren (·+1))
  have h1 : Silent (.spec (.gen .star (.lam (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) (.var 0))) t)) A)
      (.lam (.arr a (.arr b A)) t') := by
    have h := silentTypeBeta .star (.lam (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) (.var 0))) t) A
    change Silent _ (.lam (.arr ((a.ren (·+1)).plug A) (.arr ((b.ren (·+1)).plug A) A)) (t.tyPlug A)) at h
    have e : t.tyPlug A=t' := by
      unfold t t'
      change Term.app (.app (.var 0) (((x.tyRen (·+1)).ren (·+1)).tyPlug A))
        (((y.tyRen (·+1)).ren (·+1)).tyPlug A)=_
      rw [tyPlugSingleLift,tyPlugSingleLift]
    rw [Ty.plug_lift,Ty.plug_lift,e] at h
    exact h
  have h2 : Silent (.app (.lam (.arr a (.arr b A)) t') f) (.app (.app f x) y) := by
    have h := silentBeta (.arr a (.arr b A)) t' vf
    have e : t'.plug f=.app (.app f x) y := by
      unfold t'
      change Term.app (.app f ((x.ren (·+1)).plug f)) ((y.ren (·+1)).plug f)=_
      rw [plugLift,plugLift]
    rw [e] at h
    exact h
  exact silentTrans (silentAppL h1 f) h2



theorem pairUnroll {g κ Γ a b} (x : Tm g κ Γ a) (y : Tm g κ Γ b)
    (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) a 0)
    (hb : NativeLongAsk.FinitePlan.Numeric.RawLongTy (g+2)
      (NativeQuery.AddressedTypeTranslation.context g κ) b 0)
    (A : Ty) {f : Term} (vf : Value f) :
    Silent (.app (.spec (mkPair x y ha hb).term A) f) (.app (.app f x.term) y.term) :=
  rawPairUnroll a b x.term y.term A vf

theorem selectFst {a b x y xv yv} (hx : Silent x xv) (vx : Value xv)
    (hy : Silent y yv) (vy : Value yv) :
    Silent (.app (.app (.lam a (.lam b (.var 1))) x) y) xv := by
  have h1 : Silent (.app (.lam a (.lam b (.var 1))) x) (.lam b (xv.ren (·+1))) :=
    silentTrans (silentAppR hx (.lam _ _)) (silentBeta _ _ vx)
  have h2 := silentBeta b (xv.ren (·+1)) vy
  rw [plugLift] at h2
  exact silentTrans (silentAppL h1 y) (silentTrans (silentAppR hy (.lam _ _)) h2)

theorem selectSnd {a b x y xv yv} (hx : Silent x xv) (vx : Value xv)
    (hy : Silent y yv) (vy : Value yv) :
    Silent (.app (.app (.lam a (.lam b (.var 0))) x) y) yv := by
  have h1 : Silent (.app (.lam a (.lam b (.var 0))) x) (.lam b (.var 0)) :=
    silentTrans (silentAppR hx (.lam _ _)) (silentBeta _ _ vx)
  exact silentTrans (silentAppL h1 y)
    (silentTrans (silentAppR hy (.lam _ _)) (silentBeta _ _ vy))

def PairNumValue (m n : Nat) (p : Term) : Prop :=
  Value p ∧ NumRep m (pairFstTerm CN CN p) ∧ NumRep n (pairSndTerm CN CN p)

def PairNumRep (m n : Nat) (p : Term) : Prop :=
  ∃ v, Silent p v ∧ PairNumValue m n v

theorem rawPairNumRep {x y : Term} {m n : Nat}
    (hx : NumRep m x) (hy : NumRep n y) : PairNumRep m n (rawPair CN CN x y) := by
  obtain ⟨xv,ex,hx⟩ := hx
  obtain ⟨yv,ey,hy⟩ := hy
  refine ⟨_,.refl _,?_,?_,?_⟩
  · unfold rawPair; exact .gen _ _
  · exact ⟨xv,silentTrans (rawPairUnroll CN CN x y CN (.lam _ _)) (selectFst ex hx.1 ey hy.1),hx⟩
  · exact ⟨yv,silentTrans (rawPairUnroll CN CN x y CN (.lam _ _)) (selectSnd ex hx.1 ey hy.1),hy⟩

theorem rawFstNumRep {p : Term} {m n : Nat} (h : PairNumRep m n p) :
    NumRep m (pairFstTerm CN CN p) := by
  obtain ⟨v,hv,hr⟩ := h
  obtain ⟨x,ex,hx⟩ := hr.2.1
  exact ⟨x,silentTrans (silentAppL (silentSpec hv CN) _) ex,hx⟩

theorem rawSndNumRep {p : Term} {m n : Nat} (h : PairNumRep m n p) :
    NumRep n (pairSndTerm CN CN p) := by
  obtain ⟨v,hv,hr⟩ := h
  obtain ⟨x,ex,hx⟩ := hr.2.2
  exact ⟨x,silentTrans (silentAppL (silentSpec hv CN) _) ex,hx⟩


theorem mkPairNumRep {g κ Γ} (x y : Tm g κ Γ CN) {m n : Nat}
    (hx : NumRep m x.term) (hy : NumRep n y.term) :
    PairNumRep m n (mkPair x y (NativeQuery.AddressedTypeTranslation.cnKind _ _)
      (NativeQuery.AddressedTypeTranslation.cnKind _ _)).term :=
  rawPairNumRep hx hy

theorem fstNumRep {g κ Γ} (p : Tm g κ Γ (PairType CN CN)) {m n : Nat}
    (h : PairNumRep m n p.term) :
    NumRep m (fst p (NativeQuery.AddressedTypeTranslation.cnKind _ _)
      (NativeQuery.AddressedTypeTranslation.cnKind _ _)).term := by
  rw [fstTerm]
  exact rawFstNumRep h

theorem sndNumRep {g κ Γ} (p : Tm g κ Γ (PairType CN CN)) {m n : Nat}
    (h : PairNumRep m n p.term) :
    NumRep n (snd p (NativeQuery.AddressedTypeTranslation.cnKind _ _)
      (NativeQuery.AddressedTypeTranslation.cnKind _ _)).term := by
  rw [sndTerm]
  exact rawSndNumRep h


theorem termRenSub (t : Term) (f : Nat→Term) (r : Nat→Nat) :
    (t.sub f).ren r=t.sub (fun i=>(f i).ren r) := by
  induction t generalizing f r with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,Term.ren,ih]
    congr 1
    apply congrArg (fun e=>b.sub e)
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [Term.upSub,termRen_comp,upRen]
  | app a b ihA ihB => simp [Term.sub,Term.ren,ihA,ihB]
  | gen k b ih =>
    simp only [Term.sub,Term.ren,ih]
    congr 1
    apply congrArg (fun e=>b.sub e)
    funext i
    exact termRen_tyRen _ _ _ |>.symm
  | spec a b ih => simp [Term.sub,Term.ren,ih]
  | ask b ih => simp [Term.sub,Term.ren,ih]

theorem termSubLift (t : Term) (f : Nat→Term) :
    (t.ren (·+1)).sub (Term.upSub f)=(t.sub f).ren (·+1) := by
  rw [termSubRen,termRenSub]
  rfl

theorem termTyRenSub (t : Term) (f : Nat→Term) (r : Nat→Nat) :
    (t.sub f).tyRen r=(t.tyRen r).sub (fun i=>(f i).tyRen r) := by
  induction t generalizing f r with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,Term.tyRen,ih]
    congr 1
    apply congrArg (fun e=>(b.tyRen r).sub e)
    funext i
    cases i with
    | zero => rfl
    | succ i => exact termRen_tyRen _ _ _
  | app a b ihA ihB => simp [Term.sub,Term.tyRen,ihA,ihB]
  | gen k b ih =>
    simp only [Term.sub,Term.tyRen,ih]
    congr 1
    apply congrArg (fun e=>(b.tyRen (upRen r)).sub e)
    funext i
    rw [termTyRen_comp,termTyRen_comp]
    rfl
  | spec a b ih => simp [Term.sub,Term.tyRen,ih]
  | ask b ih => simp [Term.sub,Term.tyRen,ih]

theorem rawSuccSub (t : Term) (f : Nat→Term) :
    (rawSucc t).sub f=rawSucc (t.sub f) := by
  unfold rawSucc
  simp only [Term.sub,Term.upSub]
  rw [termSubLift,termSubLift,←termTyRenSub]
  rfl

theorem rawPairSub (a b : Ty) (x y : Term) (f : Nat→Term) :
    (rawPair a b x y).sub f=rawPair a b (x.sub f) (y.sub f) := by
  unfold rawPair
  simp only [Term.sub,Term.upSub]
  rw [termSubLift,termSubLift,←termTyRenSub,←termTyRenSub]

theorem pairFstSub (a b : Ty) (p : Term) (f : Nat→Term) :
    (pairFstTerm a b p).sub f=pairFstTerm a b (p.sub f) := rfl

theorem pairSndSub (a b : Ty) (p : Term) (f : Nat→Term) :
    (pairSndTerm a b p).sub f=pairSndTerm a b (p.sub f) := rfl

theorem canonicalNumeralSub (n : Nat) (f : Nat→Term) :
    (NativeLongAsk.numeral n).sub f=NativeLongAsk.numeral n := by
  unfold NativeLongAsk.numeral
  simp only [Term.sub,iterBodySub,Term.upSub]
  have e : iterTerm (.var 1) (.var 0) n=NativeLongAsk.iterateBody n := by
    induction n <;> simp [iterTerm,NativeLongAsk.iterateBody, *]
  exact congrArg (fun t=>Term.gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) t))) e

open Aperture.Bridge

/-- The literal term component of compilePR, with arbitrary term
arguments (typing is proved separately by the existing compiler). -/
def rawPR {n : Nat} (p : PR n) (xs : Fin n→Term) : Term :=
  match p with
  | .zero => NativeLongAsk.numeral 0
  | .succ => rawSucc (xs 0)
  | .proj i => xs i
  | .comp f gs => rawPR f (fun i=>rawPR (gs i) xs)
  | .recN b h =>
    let P := PairType CN CN
    let ix := pairFstTerm CN CN (.var 0)
    let acc := pairSndTerm CN CN (.var 0)
    let step := Term.lam P (rawPair CN CN (rawSucc ix)
      (rawPR h (Fin.cases acc (Fin.cases ix (fun i=>(xs i.succ).ren (·+1))))))
    let init := rawPair CN CN (NativeLongAsk.numeral 0) (rawPR b (fun i=>xs i.succ))
    pairSndTerm CN CN (.app (.app (.spec (xs 0) P) step) init)
termination_by structural p

theorem rawPRSub {n : Nat} (p : PR n) (xs : Fin n→Term) (f : Nat→Term) :
    (rawPR p xs).sub f = rawPR p (fun i=>(xs i).sub f) := by
  induction p generalizing f with
  | zero => exact canonicalNumeralSub 0 f
  | succ => exact rawSuccSub _ _
  | proj => rfl
  | comp p gs ih ihg =>
    simp only [rawPR,ih,ihg]
  | recN b h ihb ihh =>
    simp only [rawPR,pairSndSub,Term.sub,rawPairSub,rawSuccSub,pairFstSub,
      pairSndSub,Term.upSub,ihb,canonicalNumeralSub]
    congr 1
    congr 1
    congr 1
    congr 1
    apply congrArg (rawPair CN CN (rawSucc (pairFstTerm CN CN (.var 0))))
    rw [ihh]
    apply congrArg (rawPR h)
    funext i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · rfl
    · refine Fin.cases ?_ (fun k=>?_ ) j
      · rfl
      · exact termSubLift _ _


theorem pairValueOfValue {m n : Nat} {p : Term} (v : Value p)
    (h : PairNumRep m n p) : PairNumValue m n p := by
  obtain ⟨z,hz,h⟩ := h
  have e := silentValueSelf hz v
  subst z
  exact h

/-- The exact loop body of the numerical PR compiler. -/
def rawStep {n : Nat} (h : PR (n+2)) (xs : Fin (n+1)→Term) : Term :=
  let ix := pairFstTerm CN CN (.var 0)
  let acc := pairSndTerm CN CN (.var 0)
  .lam (PairType CN CN) (rawPair CN CN (rawSucc ix)
    (rawPR h (Fin.cases acc (Fin.cases ix (fun i=>(xs i.succ).ren (·+1))))))

theorem rawStepApply {n : Nat} (h : PR (n+2)) (xs : Fin (n+1)→Term)
    {p : Term} (v : Value p) :
    Silent (.app (rawStep h xs) p)
      (rawPair CN CN (rawSucc (pairFstTerm CN CN p))
        (rawPR h (Fin.cases (pairSndTerm CN CN p)
          (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ))))) := by
  let body := rawPair CN CN (rawSucc (pairFstTerm CN CN (.var 0)))
    (rawPR h (Fin.cases (pairSndTerm CN CN (.var 0))
      (Fin.cases (pairFstTerm CN CN (.var 0)) (fun i=>(xs i.succ).ren (·+1)))))
  have e := silentBeta (PairType CN CN) body v
  have eq : body.plug p =
      rawPair CN CN (rawSucc (pairFstTerm CN CN p))
        (rawPR h (Fin.cases (pairSndTerm CN CN p)
          (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ)))) := by
    unfold body Term.plug
    rw [rawPairSub,rawSuccSub,pairFstSub,rawPRSub]
    change rawPair CN CN (rawSucc (pairFstTerm CN CN p)) _ = _
    apply congrArg (rawPair CN CN (rawSucc (pairFstTerm CN CN p)))
    apply congrArg (rawPR h)
    funext i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · exact pairSndSub CN CN (.var 0) _
    · refine Fin.cases ?_ (fun k=>?_ ) j
      · exact pairFstSub CN CN (.var 0) _
      · exact plugLift _ _
  rw [eq] at e
  exact e

theorem rawPRRep {n : Nat} (p : PR n) (xs : Fin n→Term) (ν : Fin n→Nat)
    (h : ∀ i, NumRep (ν i) (xs i)) : NumRep (p.eval ν) (rawPR p xs) := by
  induction p with
  | zero => exact canonicalNumRep 0
  | succ => exact rawSuccRep (xs 0) (h 0)
  | proj i => exact h i
  | comp p gs ih ihg =>
    exact ih (fun i=>rawPR (gs i) xs) (fun i=>(gs i).eval ν)
      (fun i=>ihg i xs ν h)
  | @recN n b hpr ihb ihh =>
    let init := rawPair CN CN (NativeLongAsk.numeral 0) (rawPR b (fun i=>xs i.succ))
    let step := rawStep hpr xs
    let vals := fun j => (PR.recN b hpr).eval (Fin.cases j (fun i=>ν i.succ))
    have vinit : Value init := .gen _ _
    have vstep : Value step := .lam _ _
    have hinit : PairNumValue 0 (vals 0) init :=
      pairValueOfValue vinit (rawPairNumRep (canonicalNumRep 0) (ihb _ _ (fun i=>h i.succ)))
    have run : ∀ j, ∃ p : Term, ValueIteration step j init p ∧ PairNumValue j (vals j) p := by
      intro j
      induction j with
      | zero => exact ⟨init,.zero _ vinit,hinit⟩
      | succ j ih =>
        obtain ⟨p,iter,rep⟩ := ih
        have first := rep.2.1
        have second := rep.2.2
        let ins : Fin (n+2)→Term := Fin.cases (pairSndTerm CN CN p) (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ))
        let nums : Fin (n+2)→Nat := Fin.cases (vals j) (Fin.cases j (fun i=>ν i.succ))
        have hargs : ∀ i, NumRep (nums i) (ins i) := by
          intro i
          refine Fin.cases second (fun r=>?_ ) i
          refine Fin.cases first (fun k=>h k.succ) r
        have hrec := ihh ins nums hargs
        have rep' := rawPairNumRep (rawSuccRep _ first) hrec
        obtain ⟨q,hq,rq⟩ := rep'
        have hs := silentTrans (rawStepApply hpr xs rep.1) hq
        exact ⟨q,.succ iter hs rq.1,rq⟩
    obtain ⟨p,iter,rep⟩ := run (ν 0)
    have hs := numEliminate (h 0) (PairType CN CN) vstep vinit iter
    have eq : vals (ν 0)=(PR.recN b hpr).eval ν := by
      unfold vals
      congr 1
      funext i
      exact Fin.cases rfl (fun j=>rfl) i
    rw [←eq]
    change NumRep (vals (ν 0)) (pairSndTerm CN CN (.app (.app (.spec (xs 0) (PairType CN CN)) step) init))
    exact rawSndNumRep (m:=ν 0) ⟨p,hs,rep⟩


open NativeQuery.NativePrimitiveRecursion

theorem tmFinCasesTerm {g κ Γ a n} (x : Tm g κ Γ a)
    (f : Fin n→Tm g κ Γ a) (i : Fin (n+1)) :
    (Fin.cases (motive:=fun _=>Tm g κ Γ a) x f i).term=
      Fin.cases (motive:=fun _=>Term) x.term (fun j=>(f j).term) i := by
  refine Fin.cases rfl (fun j=>rfl) i

set_option linter.unusedSimpArgs false in
theorem compilePRTerm {g κ Γ n} (p : PR n) (xs : Fin n→Tm g κ Γ CN) :
    (compilePR p xs).term = rawPR p (fun i=>(xs i).term) := by
  induction p generalizing Γ with
  | zero => exact numeralBuilderTerm 0
  | succ => exact succNumTerm (xs 0)
  | proj => rfl
  | comp p gs ih ihg =>
    rw [compilePR,rawPR,ih]
    congr 1
    funext i
    exact ihg i _
  | recN b h ihb ihh =>
    simp [compilePR,rawPR,rawStep,rawSucc,rawPair,iterate,Tm.app,Tm.spec,Tm.lam,Tm.var,
      Tm.weak,Tm.rename,mkPairTerm,fstTerm,sndTerm,succNumTerm,numeralBuilderTerm,tmFinCasesTerm,ihb,ihh]

theorem compilePRRep {g κ Γ n} (p : PR n) (xs : Fin n→Tm g κ Γ CN)
    (ν : Fin n→Nat) (h : ∀ i, NumRep (ν i) (xs i).term) :
    NumRep (p.eval ν) (compilePR p xs).term := by
  rw [compilePRTerm]
  exact rawPRRep _ _ _ h

#print axioms compilePRTerm
#print axioms compilePRRep

#print axioms rawStepApply
#print axioms rawPRRep

#print axioms termSubLift
#print axioms termTyRenSub
#print axioms rawSuccSub
#print axioms rawPairSub
#print axioms rawPRSub

#print axioms rawSuccRep
#print axioms rawPairNumRep
#print axioms rawFstNumRep
#print axioms rawSndNumRep
#print axioms mkPairTerm
#print axioms fstTerm
#print axioms sndTerm
#print axioms pairUnroll
#print axioms mkPairNumRep
#print axioms fstNumRep
#print axioms sndNumRep

#print axioms silentAppToValue
#print axioms replayArg
#print axioms numEliminateTerms

#print axioms numeralBuilderTerm
#print axioms succUnroll
#print axioms succNumRep

#print axioms silentTrans
#print axioms plugLift
#print axioms canonicalNumeralUnroll
#print axioms canonicalNumValue
#print axioms canonicalNumRep

open NativeQuery.NativeAnnotationErasure

theorem shapeSilent {t u : Term} (h : Silent t u) :
    ∀ v, shape v=shape t → ∃ w, Silent v w ∧ shape w=shape u := by
  induction h with
  | refl => intro v e; exact ⟨v,.refl _,e⟩
  | step h _ ih =>
    intro v e
    obtain ⟨z,hz,ez⟩ := shapeSelected h v e
    obtain ⟨w,hw,ew⟩ := ih z ez
    exact ⟨w,.step hz hw,ew⟩

def ShapeNumValue (n : Nat) (t : Term) : Prop :=
  ∃ v, NumValue n v ∧ shape t=shape v

def ShapeNumRep (n : Nat) (t : Term) : Prop :=
  ∃ v, NumRep n v ∧ shape t=shape v

theorem ShapeNumValue.value {n t} (h : ShapeNumValue n t) : Value t :=
  let ⟨_,hv,e⟩ := h
  shapeValue e.symm hv.1

theorem ShapeNumValue.congr {n t u} (h : ShapeNumValue n t) (e : shape u=shape t) :
    ShapeNumValue n u :=
  let ⟨v,hv,ev⟩ := h
  ⟨v,hv,e.trans ev⟩

theorem ShapeNumRep.congr {n t u} (h : ShapeNumRep n t) (e : shape u=shape t) :
    ShapeNumRep n u :=
  let ⟨v,hv,ev⟩ := h
  ⟨v,hv,e.trans ev⟩

theorem ShapeNumRep.reduce {n t} (h : ShapeNumRep n t) :
    ∃ v, Silent t v ∧ ShapeNumValue n v := by
  obtain ⟨u,⟨w,hw,hn⟩,e⟩ := h
  obtain ⟨v,hv,ev⟩ := shapeSilent hw t e
  exact ⟨v,hv,w,hn,ev⟩

theorem ShapeNumValue.rep {n t} (h : ShapeNumValue n t) : ShapeNumRep n t :=
  let ⟨v,hv,e⟩ := h
  ⟨v,⟨v,.refl _,hv⟩,e⟩

theorem NumValue.shapeRep {n t} (h : NumValue n t) : ShapeNumValue n t := ⟨t,h,rfl⟩

theorem NumRep.shapeRep {n t} (h : NumRep n t) : ShapeNumRep n t := ⟨t,h,rfl⟩

theorem rawPRShape {n} (p : PR n) (xs ys : Fin n→Term)
    (h : ∀ i, shape (xs i)=shape (ys i)) : shape (rawPR p xs)=shape (rawPR p ys) := by
  induction p with
  | zero => rfl
  | succ =>
    simp only [rawPR,rawSucc,shape,shapeTyRen,shapeRen,h]
  | proj i => exact h i
  | comp p gs ih ihg => exact ih _ _ (fun i=>ihg i _ _ h)
  | recN b hpr ihb ihh =>
    have eb := ihb (fun i=>xs i.succ) (fun i=>ys i.succ) (fun i=>h i.succ)
    have eh := ihh
      (Fin.cases (pairSndTerm CN CN (.var 0)) (Fin.cases (pairFstTerm CN CN (.var 0)) (fun i=>(xs i.succ).ren (·+1))))
      (Fin.cases (pairSndTerm CN CN (.var 0)) (Fin.cases (pairFstTerm CN CN (.var 0)) (fun i=>(ys i.succ).ren (·+1))))
      (by intro i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>by simp only [Fin.cases_succ,shapeRen,h]) j) i)
    simp only [rawPR,rawPair,rawSucc,pairSndTerm,pairFstTerm,shape,shapeTyRen,shapeRen,h,eb]
    simp only [pairSndTerm,pairFstTerm] at eh
    rw [eh]

theorem rawPRShapeRep {n} (p : PR n) (xs : Fin n→Term) (ν : Fin n→Nat)
    (h : ∀ i, ShapeNumRep (ν i) (xs i)) :
    ShapeNumRep (p.eval ν) (rawPR p xs) := by
  classical
  let ys := fun i=>Classical.choose (h i)
  have e : ∀ i, shape (xs i)=shape (ys i) := fun i=>(Classical.choose_spec (h i)).2
  exact ⟨rawPR p ys,rawPRRep p ys ν (fun i=>(Classical.choose_spec (h i)).1),rawPRShape p xs ys e⟩

theorem compilePRShapeRep {g κ Γ n} (p : PR n) (xs : Fin n→Tm g κ Γ CN)
    (ν : Fin n→Nat) (h : ∀ i, ShapeNumRep (ν i) (xs i).term) :
    ShapeNumRep (p.eval ν) (compilePR p xs).term := by
  rw [compilePRTerm]
  exact rawPRShapeRep _ _ _ h

#print axioms shapeSilent
#print axioms rawPRShapeRep
#print axioms compilePRShapeRep


def rawThunk (t : Term) : Term := .lam CN (t.ren (·+1))
def rawIfZero (x y z : Term) : Term :=
  let A := Ty.arr CN CN
  .app (.app (.app (.spec x A) (.lam A ((rawThunk z).ren (·+1)))) (rawThunk y))
    (NativeLongAsk.numeral 0)

theorem rawThunkApply {t x} (hx : Value x) :
    Silent (.app (rawThunk t) x) t := by
  simpa [rawThunk,plugLift] using silentBeta CN (t.ren (·+1)) hx

theorem rawIfZeroRun {n : Nat} {x y z : Term} (h : NumRep n x) :
    Silent (rawIfZero x y z) (if n=0 then y else z) := by
  let A := Ty.arr CN CN
  let f := Term.lam A ((rawThunk z).ren (·+1))
  let b := rawThunk y
  have vf : Value f := .lam _ _
  have vb : Value b := .lam _ _
  have it : ValueIteration f n b (if n=0 then b else rawThunk z) := by
    clear h
    induction n with
    | zero => exact .zero _ vb
    | succ n ih =>
      have hp : Value (if n=0 then b else rawThunk z) := by
        split <;> exact .lam _ _
      have e : Silent (.app f (if n=0 then b else rawThunk z)) (rawThunk z) := by
        simpa [f,plugLift] using silentBeta A ((rawThunk z).ren (·+1)) hp
      simpa using ValueIteration.succ ih e (Value.lam _ _)
  have hs := numEliminate h A vf vb it
  have hx : Value (NativeLongAsk.numeral 0) := .gen _ _
  have finish : Silent (.app (if n=0 then b else rawThunk z) (NativeLongAsk.numeral 0))
      (if n=0 then y else z) := by
    split <;> exact rawThunkApply hx
  exact silentTrans (silentAppL hs _) finish

theorem rawIfZeroShapeRun {n : Nat} {x y z : Term} (h : ShapeNumRep n x) :
    ∃ u, Silent (rawIfZero x y z) u ∧ shape u=shape (if n=0 then y else z) := by
  obtain ⟨v,hv,e⟩ := h
  apply shapeSilent (rawIfZeroRun (y:=y) (z:=z) hv)
  simp [rawIfZero,shape,e]

theorem rawThunkSub (t : Term) (s : Nat→Term) :
    (rawThunk t).sub s=rawThunk (t.sub s) := by
  simp [rawThunk,Term.sub,termSubLift]

theorem rawIfZeroSub (x y z : Term) (s : Nat→Term) :
    (rawIfZero x y z).sub s=rawIfZero (x.sub s) (y.sub s) (z.sub s) := by
  simp [rawIfZero,Term.sub,rawThunkSub,termSubLift,canonicalNumeralSub]

#print axioms rawIfZeroRun
#print axioms rawIfZeroShapeRun
#print axioms rawIfZeroSub

end NativeQuery.NativeSelectedSemantics
