import ParameterFreeReadersCoding.VeblenWitness.Schedule
import ParameterFreeReaders.StreamSemantics

namespace ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def Quiet (t : Term) (e : List Value) (v : Value) : Prop :=
  ∀ g q, Eval recurringOp g t e q v q
def QuietApp (f a v : Value) : Prop := ∀ g q, Apply recurringOp g f a q v q
def QuietOpen (f v : Value) : Prop := ∀ g q, ∃ t e,
  f = .poly t e ∧ Eval recurringOp g t e q v q
def QuietIter (f : Value) (i n : Nat) (z v : Value) : Prop :=
  ∀ g q, Iterate recurringOp g f i n z q v q

namespace Quiet
theorem var {i : Nat} {e : List Value} {v : Value} (h : e[i]?=some v) :
    Quiet (.var i) e v := fun _ _ => Eval.var h
theorem num (n : Nat) (e : List Value) : Quiet (.num n) e (.num n) :=
  fun _ _ => Eval.num
theorem lam (t : Term) (e : List Value) : Quiet (.lam t) e (.lam t e) :=
  fun _ _ => Eval.lam
theorem gen (t : Term) (e : List Value) : Quiet (.gen t) e (.poly t e) :=
  fun _ _ => Eval.gen
theorem app {f x : Term} {e : List Value} {vf vx v : Value}
    (hf : Quiet f e vf) (hx : Quiet x e vx) (h : QuietApp vf vx v) :
    Quiet (.app f x) e v := fun g q => Eval.app (hf g q) (hx g q) (h g q)
theorem beta {t : Term} {e : List Value} {a v : Value} (h : Quiet t (a::e) v) :
    QuietApp (.lam t e) a v := fun g q => Apply.beta (h g q)
theorem openPoly {t : Term} {e : List Value} {v : Value} (h : Quiet t e v) :
    QuietOpen (.poly t e) v := fun g q => ⟨t,e,rfl,h g q⟩
theorem spec {t : Term} {e : List Value} {f v : Value}
    (h : Quiet t e f) (ho : QuietOpen f v) : Quiet (.spec t) e v := by
  intro g q
  obtain ⟨b,ρ,hf,hb⟩ := ho g q
  rw [hf] at h
  exact Eval.spec (h g q) hb
theorem recur {n z s : Term} {e : List Value} {k : Nat} {a f v : Value}
    (hn : Quiet n e (.num k)) (hz : Quiet z e a) (hs : Quiet s e f)
    (h : QuietIter f 0 k a v) : Quiet (.recur n z s) e v :=
  fun g q => Eval.recur (hn g q) (hz g q) (hs g q) (h g q)
theorem prim {c x y : Nat} {t u : Term} {e : List Value}
    (ht : Quiet t e (.num x)) (hu : Quiet u e (.num y)) :
    Quiet (.prim c t u) e (.num (recurringOp c x y)) :=
  fun g q => Eval.prim (ht g q) (hu g q)
end Quiet

namespace QuietIter
theorem zero (f z : Value) (i : Nat) : QuietIter f i 0 z z :=
  fun _ _ => Iterate.zero
theorem succ {f z a b v : Value} {i n : Nat}
    (ha : QuietApp f (.num i) a) (hb : QuietApp a z b)
    (h : QuietIter f (i+1) n b v) : QuietIter f i (n+1) z v :=
  fun g q => Iterate.succ (ha g q) (hb g q) (h g q)
end QuietIter

inductive OShape where
  | zero
  | succ (u : OShape)
  | lim (f : Nat→OShape)

def OShape.fold {α : Type} (z : α) (s : α→α) (l : (Nat→α)→α) : OShape→α
  | .zero=>z
  | .succ t=>s (fold z s l t)
  | .lim f=>l (fun n=>fold z s l (f n))

def FoldEval (v vz vs vl w : Value) : Prop :=
  ∃ u0 u1 u2, QuietOpen v u0 ∧ QuietApp u0 vz u1 ∧
    QuietApp u1 vs u2 ∧ QuietApp u2 vl w

def folds (t z s l : Term) : Term := .app (.app (.app (.spec t) z) s) l

theorem FoldEval.quiet {v vz vs vl w : Value} (h : FoldEval v vz vs vl w)
    {t z s l : Term} {e : List Value}
    (ht : Quiet t e v) (hz : Quiet z e vz) (hs : Quiet s e vs) (hl : Quiet l e vl) :
    Quiet (folds t z s l) e w := by
  obtain ⟨u0,u1,u2,ho,h0,h1,h2⟩ := h
  exact Quiet.app (Quiet.app (Quiet.app (Quiet.spec ht ho) hz h0) hs h1) hl h2

def RealFn {α β : Type} (P : α→Value→Prop) (Q : β→Value→Prop)
    (f : α→β) (v : Value) : Prop :=
  ∀ a w, P a w → ∃ u, QuietApp v w u ∧ Q (f a) u

def NatRep (n : Nat) (v : Value) : Prop := v=.num n

def Represents (t : OShape) (v : Value) : Prop :=
  ∀ (α : Type) (R : α→Value→Prop) (z : α) (s : α→α) (l : (Nat→α)→α)
      (vz vs vl : Value), R z vz → RealFn R R s vs →
      RealFn (RealFn NatRep R) R l vl →
      ∃ w, FoldEval v vz vs vl w ∧ R (t.fold z s l) w

abbrev TreeFn := RealFn Represents Represents

def zeroCtorBody : Term := .lam (.lam (.lam (.var 2)))
def succCtorBody : Term := .gen (.lam (.lam (.lam
  (.app (.var 1) (folds (.var 3) (.var 2) (.var 1) (.var 0))))))
def limCallbackBody : Term := folds (.app (.var 4) (.var 0)) (.var 3) (.var 2) (.var 1)
def limCtorBody : Term := .gen (.lam (.lam (.lam
  (.app (.var 0) (.lam limCallbackBody)))))

theorem zeroTermExact : zeroTree.term = .gen zeroCtorBody := rfl
theorem succTermExact : succTree.term = .lam succCtorBody := rfl
theorem limTermExact : limitTree.term = .lam limCtorBody := rfl

theorem zeroRep (e : List Value) : Represents .zero (.poly zeroCtorBody e) := by
  intro α rel z s l vz vs vl hz hs hl
  refine ⟨vz,?_,hz⟩
  exact ⟨_,_,_,Quiet.openPoly (Quiet.lam _ _),
    Quiet.beta (Quiet.lam _ _),Quiet.beta (Quiet.lam _ _),
    Quiet.beta (Quiet.var rfl)⟩

theorem zeroEval (e : List Value) : Quiet zeroTree.term e (.poly zeroCtorBody e) :=
  zeroTermExact ▸ Quiet.gen _ _

theorem succRep {t : OShape} {v : Value} (ht : Represents t v) (e : List Value) :
    Represents (.succ t) (.poly (.lam (.lam (.lam
    (.app (.var 1) (folds (.var 3) (.var 2) (.var 1) (.var 0)))))) (v::e)) := by
  intro α rel z s l vz vs vl hz hs hl
  obtain ⟨w,hw,hr⟩ := ht α rel z s l vz vs vl hz hs hl
  obtain ⟨u,hu,hur⟩ := hs _ _ hr
  refine ⟨u,?_,hur⟩
  refine ⟨_,_,_,Quiet.openPoly (Quiet.lam _ _), Quiet.beta (Quiet.lam _ _),
    Quiet.beta (Quiet.lam _ _),Quiet.beta ?_⟩
  exact Quiet.app (Quiet.var rfl)
    (hw.quiet (Quiet.var rfl) (Quiet.var rfl) (Quiet.var rfl) (Quiet.var rfl)) hu

theorem succFn (e : List Value) :
    TreeFn OShape.succ (.lam succCtorBody e) := by
  intro t v ht
  exact ⟨_,Quiet.beta (Quiet.gen _ _),succRep ht e⟩

theorem succCtorEval (e : List Value) : Quiet succTree.term e (.lam succCtorBody e) :=
  succTermExact ▸ Quiet.lam _ _

theorem limFn (e : List Value) :
    RealFn (RealFn NatRep Represents) Represents OShape.lim (.lam limCtorBody e) := by
  intro f vf hf
  refine ⟨_,Quiet.beta (Quiet.gen _ _),?_⟩
  intro α rel z s l vz vs vl hz hs hl
  have hr : RealFn NatRep rel (fun n=> (f n).fold z s l)
      (.lam limCallbackBody (vl::vs::vz::vf::e)) := by
    intro n vn hn
    subst vn
    obtain ⟨r,hr,hrt⟩ := hf n (.num n) rfl
    obtain ⟨w,hw,hwr⟩ := hrt α rel z s l vz vs vl hz hs hl
    refine ⟨w,Quiet.beta ?_,hwr⟩
    exact hw.quiet (Quiet.app (Quiet.var rfl) (Quiet.var rfl) hr)
      (Quiet.var rfl) (Quiet.var rfl) (Quiet.var rfl)
  obtain ⟨w,hw,hwr⟩ := hl _ _ hr
  refine ⟨w,?_,hwr⟩
  refine ⟨_,_,_,Quiet.openPoly (Quiet.lam _ _),Quiet.beta (Quiet.lam _ _),
    Quiet.beta (Quiet.lam _ _),Quiet.beta ?_⟩
  exact Quiet.app (Quiet.var rfl) (Quiet.lam _ _) hw

theorem limCtorEval (e : List Value) : Quiet limitTree.term e (.lam limCtorBody e) :=
  limTermExact ▸ Quiet.lam _ _

def addShape (a b : OShape) : OShape := b.fold a .succ .lim

def addBody : Term := folds (.var 0) (.var 1) succTree.term limitTree.term

theorem addTermExact : addTree.term = .lam (.lam addBody) := rfl

theorem addEval (e : List Value) : Quiet addTree.term e (.lam (.lam addBody) e) :=
  addTermExact ▸ Quiet.lam _ _

theorem addFn (e : List Value) :
    RealFn Represents TreeFn addShape (.lam (.lam addBody) e) := by
  intro a va ha
  refine ⟨.lam addBody (va::e), Quiet.beta (Quiet.lam _ _),?_⟩
  intro b vb hb
  let env := vb::va::e
  obtain ⟨w,hw,hr⟩ := hb OShape Represents a .succ .lim va
    (.lam succCtorBody env) (.lam limCtorBody env) ha
    (succFn env) (limFn env)
  refine ⟨w,Quiet.beta ?_,hr⟩
  exact hw.quiet (Quiet.var rfl) (Quiet.var rfl) (succCtorEval env) (limCtorEval env)

/-- Ordinary numerical recursion over the abstract representation. -/
def iter {α : Type} (f : Nat→α→α) : Nat→Nat→α→α
  | _,0,z=>z
  | i,n+1,z=>iter f (i+1) n (f i z)

theorem iterReal {α : Type} {R : α→Value→Prop} {f : Nat→α→α} {step : Value}
    (hstep : RealFn NatRep (RealFn R R) f step)
    (i n : Nat) (z : α) (v : Value) (hz : R z v) :
    ∃ u, QuietIter step i n v u ∧ R (iter f i n z) u := by
  induction n generalizing i z v with
  | zero => exact ⟨v,QuietIter.zero step v i,hz⟩
  | succ n ih =>
    obtain ⟨a,ha,har⟩ := hstep i (.num i) rfl
    obtain ⟨b,hb,hbr⟩ := har z v hz
    obtain ⟨u,hu,hur⟩ := ih (i+1) _ _ hbr
    exact ⟨u,QuietIter.succ ha hb hu,hur⟩

#print axioms zeroRep
#print axioms succRep
#print axioms limFn
#print axioms addFn
#print axioms iterReal

def timesShape (a : OShape) : OShape :=
  .lim (fun n=>iter (fun _ x=>addShape x a) 0 n .zero)

def timesStepBody : Term := .app (.app addTree.term (.var 0)) (.var 3)
def timesCallbackBody : Term :=
  .recur (.var 0) zeroTree.term (.lam (.lam timesStepBody))
def timesBody : Term := .app limitTree.term (.lam timesCallbackBody)
theorem timesTermExact : timesOmegaTree.term = .lam timesBody := rfl

theorem timesFn (e : List Value) : TreeFn timesShape (.lam timesBody e) := by
  intro a va ha
  let env := va::e
  have hcb : RealFn NatRep Represents (fun n=>iter (fun _ x=>addShape x a) 0 n .zero)
      (.lam timesCallbackBody env) := by
    intro n vn hn
    subst vn
    let env' := Value.num n::env
    have hstep : RealFn NatRep TreeFn (fun _ x=>addShape x a)
        (.lam (.lam timesStepBody) env') := by
      intro i vi hi
      subst vi
      refine ⟨.lam timesStepBody (.num i::env'), Quiet.beta (Quiet.lam _ _),?_⟩
      intro x vx hx
      let env'' := vx::Value.num i::env'
      obtain ⟨u,hu,hur⟩ := addFn env'' x vx hx
      obtain ⟨w,hw,hwr⟩ := hur a va ha
      exact ⟨w,Quiet.beta (Quiet.app (Quiet.app (addEval env'') (Quiet.var rfl) hu)
        (Quiet.var rfl) hw),hwr⟩
    obtain ⟨w,hw,hwr⟩ := iterReal hstep 0 n .zero _ (zeroRep env')
    exact ⟨w,Quiet.beta (Quiet.recur (Quiet.var rfl) (zeroEval env')
      (Quiet.lam _ _) hw),hwr⟩
  obtain ⟨w,hw,hr⟩ := limFn env _ _ hcb
  exact ⟨w,Quiet.beta (Quiet.app (limCtorEval env) (Quiet.lam _ _) hw),hr⟩

theorem timesEval (e : List Value) :
    Quiet timesOmegaTree.term e (.lam timesBody e) := timesTermExact ▸ Quiet.lam _ _

def expShape (a : OShape) : OShape := a.fold (.succ .zero) timesShape .lim
def expBody : Term := folds (.var 0) (.app succTree.term zeroTree.term)
  timesOmegaTree.term limitTree.term
theorem expTermExact : expTree.term = .lam expBody := rfl

theorem expFn (e : List Value) : TreeFn expShape (.lam expBody e) := by
  intro a va ha
  let env := va::e
  obtain ⟨b,hb,hbr⟩ := succFn env .zero _ (zeroRep env)
  obtain ⟨w,hw,hwr⟩ := ha OShape Represents (.succ .zero) timesShape .lim b
    (.lam timesBody env) (.lam limCtorBody env) hbr (timesFn env) (limFn env)
  refine ⟨w,Quiet.beta ?_,hwr⟩
  exact hw.quiet (Quiet.var rfl)
    (Quiet.app (succCtorEval env) (zeroEval env) hb) (timesEval env) (limCtorEval env)

theorem expEval (e : List Value) : Quiet expTree.term e (.lam expBody e) :=
  expTermExact ▸ Quiet.lam _ _

def commonStep (h : Nat→OShape→OShape) (i : Nat) (x : OShape) : OShape :=
  .succ (h (recurringOp 0 i 0) x)
def commonShape (h : Nat→OShape→OShape) (a : OShape) : OShape :=
  .lim (fun n=>iter (commonStep h) 0 n (.succ a))

def commonStepBody : Term :=
  .app succTree.term (.app (.app (.var 4) (.prim 0 (.var 1) (.num 0))) (.var 0))
def commonCallbackBody : Term :=
  .recur (.var 0) (.app succTree.term (.var 1)) (.lam (.lam commonStepBody))
def commonBody : Term := .app limitTree.term (.lam commonCallbackBody)
theorem commonTermExact : commonNext.term = .lam (.lam commonBody) := rfl
abbrev FamilyRep := RealFn NatRep TreeFn

theorem commonFn (e : List Value) :
    RealFn FamilyRep TreeFn commonShape (.lam (.lam commonBody) e) := by
  intro h vh hh
  refine ⟨.lam commonBody (vh::e), Quiet.beta (Quiet.lam _ _),?_⟩
  intro a va ha
  let env := va::vh::e
  have hcb : RealFn NatRep Represents
      (fun n=>iter (commonStep h) 0 n (.succ a)) (.lam commonCallbackBody env) := by
    intro n vn hn
    subst vn
    let env' := Value.num n::env
    obtain ⟨b,hb,hbr⟩ := succFn env' a va ha
    have hstep : RealFn NatRep TreeFn (commonStep h)
        (.lam (.lam commonStepBody) env') := by
      intro i vi hi
      subst vi
      refine ⟨.lam commonStepBody (.num i::env'),Quiet.beta (Quiet.lam _ _),?_⟩
      intro x vx hx
      let env'' := vx::Value.num i::env'
      obtain ⟨f,hf,hfr⟩ := hh (recurringOp 0 i 0) (.num _) rfl
      obtain ⟨y,hy,hyr⟩ := hfr x vx hx
      obtain ⟨w,hw,hwr⟩ := succFn env'' _ y hyr
      refine ⟨w,Quiet.beta ?_,hwr⟩
      exact Quiet.app (succCtorEval env'')
        (Quiet.app (Quiet.app (Quiet.var rfl)
          (Quiet.prim (Quiet.var rfl) (Quiet.num _ _)) hf)
          (Quiet.var rfl) hy) hw
    obtain ⟨w,hw,hwr⟩ := iterReal hstep 0 n _ b hbr
    exact ⟨w,Quiet.beta (Quiet.recur (Quiet.var rfl)
      (Quiet.app (succCtorEval env') (Quiet.var rfl) hb) (Quiet.lam _ _) hw),hwr⟩
  obtain ⟨w,hw,hwr⟩ := limFn env _ _ hcb
  exact ⟨w,Quiet.beta (Quiet.app (limCtorEval env) (Quiet.lam _ _) hw),hwr⟩

theorem commonEval (e : List Value) : Quiet commonNext.term e (.lam (.lam commonBody) e) :=
  commonTermExact ▸ Quiet.lam _ _

def enumShape (h : Nat→OShape→OShape) (a : OShape) : OShape :=
  a.fold (commonShape h .zero) (commonShape h) .lim
def enumStepTerm : Term := .app commonNext.term (.var 1)
def enumBaseTerm : Term := .app enumStepTerm zeroTree.term
def enumBody : Term := folds (.var 0) enumBaseTerm enumStepTerm limitTree.term
theorem enumTermExact : enumTree.term = .lam (.lam enumBody) := rfl

theorem enumFn (e : List Value) :
    RealFn FamilyRep TreeFn enumShape (.lam (.lam enumBody) e) := by
  intro h vh hh
  refine ⟨.lam enumBody (vh::e),Quiet.beta (Quiet.lam _ _),?_⟩
  intro a va ha
  let env := va::vh::e
  obtain ⟨f,hf,hfr⟩ := commonFn env h vh hh
  obtain ⟨b,hb,hbr⟩ := hfr .zero _ (zeroRep env)
  obtain ⟨w,hw,hwr⟩ := ha OShape Represents (commonShape h .zero) (commonShape h)
    .lim b f (.lam limCtorBody env) hbr hfr (limFn env)
  have he : Quiet enumStepTerm env f :=
    Quiet.app (commonEval env) (Quiet.var rfl) hf
  exact ⟨w,Quiet.beta (hw.quiet (Quiet.var rfl) (Quiet.app he (zeroEval env) hb)
    he (limCtorEval env)),hwr⟩

theorem enumEval (e : List Value) : Quiet enumTree.term e (.lam (.lam enumBody) e) :=
  enumTermExact ▸ Quiet.lam _ _

def veblenSuccShape (h : OShape→OShape) : OShape→OShape :=
  enumShape (fun _=>h)
def veblenShape (a : OShape) : OShape→OShape :=
  a.fold expShape veblenSuccShape enumShape
def veblenSuccBody : Term := .app enumTree.term (.lam (.var 1))
def veblenBody : Term := folds (.var 0) expTree.term (.lam veblenSuccBody) enumTree.term
theorem veblenTermExact : veblenTree.term = .lam veblenBody := rfl

theorem veblenSuccFn (e : List Value) :
    RealFn TreeFn TreeFn veblenSuccShape (.lam veblenSuccBody e) := by
  intro h vh hh
  let env := vh::e
  have hconst : FamilyRep (fun _=>h) (.lam (.var 1) env) := by
    intro i vi hi
    exact ⟨vh,Quiet.beta (Quiet.var rfl),hh⟩
  obtain ⟨u,hu,hur⟩ := enumFn env _ _ hconst
  exact ⟨u,Quiet.beta (Quiet.app (enumEval env) (Quiet.lam _ _) hu),hur⟩

theorem veblenFn (e : List Value) :
    RealFn Represents TreeFn veblenShape (.lam veblenBody e) := by
  intro a va ha
  let env := va::e
  obtain ⟨w,hw,hwr⟩ := ha (OShape→OShape) TreeFn expShape veblenSuccShape enumShape
    (.lam expBody env) (.lam veblenSuccBody env) (.lam (.lam enumBody) env)
    (expFn env) (veblenSuccFn env) (enumFn env)
  exact ⟨w,Quiet.beta (hw.quiet (Quiet.var rfl) (expEval env)
    (Quiet.lam _ _) (enumEval env)),hwr⟩

theorem veblenEval (e : List Value) : Quiet veblenTree.term e (.lam veblenBody e) :=
  veblenTermExact ▸ Quiet.lam _ _

def gammaStep (_ : Nat) (a : OShape) : OShape := veblenShape a .zero
def gammaShape : OShape := .lim (fun n=>iter gammaStep 0 n (.succ .zero))
def gammaStepBody : Term := .app (.app veblenTree.term (.var 0)) zeroTree.term
def gammaCallbackBody : Term :=
  .recur (.var 0) (.app succTree.term zeroTree.term) (.lam (.lam gammaStepBody))
theorem gammaTermExact : gammaTree.term = .app limitTree.term (.lam gammaCallbackBody) := rfl

theorem gammaRep (e : List Value) : ∃ v, Quiet gammaTree.term e v ∧ Represents gammaShape v := by
  have hcb : RealFn NatRep Represents
      (fun n=>iter gammaStep 0 n (.succ .zero)) (.lam gammaCallbackBody e) := by
    intro n vn hn
    subst vn
    let env := Value.num n::e
    obtain ⟨b,hb,hbr⟩ := succFn env .zero _ (zeroRep env)
    have hstep : RealFn NatRep TreeFn gammaStep (.lam (.lam gammaStepBody) env) := by
      intro i vi hi
      subst vi
      refine ⟨.lam gammaStepBody (.num i::env),Quiet.beta (Quiet.lam _ _),?_⟩
      intro a va ha
      let env' := va::Value.num i::env
      obtain ⟨f,hf,hfr⟩ := veblenFn env' a va ha
      obtain ⟨w,hw,hwr⟩ := hfr .zero _ (zeroRep env')
      exact ⟨w,Quiet.beta (Quiet.app (Quiet.app (veblenEval env') (Quiet.var rfl) hf)
        (zeroEval env') hw),hwr⟩
    obtain ⟨w,hw,hwr⟩ := iterReal hstep 0 n _ b hbr
    exact ⟨w,Quiet.beta (Quiet.recur (Quiet.var rfl)
      (Quiet.app (succCtorEval env) (zeroEval env) hb) (Quiet.lam _ _) hw),hwr⟩
  obtain ⟨w,hw,hwr⟩ := limFn e _ _ hcb
  exact ⟨w,gammaTermExact ▸ Quiet.app (limCtorEval e) (Quiet.lam _ _) hw,hwr⟩

theorem gammaSuccRep (e : List Value) :
    ∃ v, Quiet gammaSuccTree.term e v ∧ Represents (.succ gammaShape) v := by
  obtain ⟨v,hv,hvr⟩ := gammaRep e
  obtain ⟨w,hw,hwr⟩ := succFn e _ v hvr
  exact ⟨w,Quiet.app (succCtorEval e) hv hw,hwr⟩

#print axioms timesFn
#print axioms expFn
#print axioms commonFn
#print axioms enumFn
#print axioms veblenFn
#print axioms gammaRep
#print axioms gammaSuccRep
end ParameterFreeReaders.VeblenWitness
