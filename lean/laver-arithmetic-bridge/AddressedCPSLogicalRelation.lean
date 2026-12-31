import NativeCPSRuntime
import NativeSelectedSemantics
import AddressedCPSCompiler

/-! Logical relations for actual native CPS execution and the original
addressed source jobs. A successful result carries a source Run witness;
early failure is a distinct outcome. All value candidates respect the
annotation shape, so specialization does not require equality of annotations. -/
namespace NativeQuery.AddressedCPSLogicalRelation
open NativeLongAsk NativeLazyReceipt
open NativeAnnotationErasure NativeStreamTrace NativeCPSRuntime NativeSelectedSemantics
open Aperture.Pure.Oracle (Data Job Run Env)
open Aperture.Tier (Alg Obj Dict sem Strict push)

structure Candidate where
  holds : Data → Term → Prop
  shapeInvariant : ∀ {d t u}, holds d t → shape u = shape t → holds d u

instance : CoeFun Candidate (fun _ => Data → Term → Prop) := ⟨Candidate.holds⟩

variable {r : Nat → Nat} {S : Nat → Term → Prop} {F : Nat → Term → Prop}

def Comp (r : Nat → Nat) (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (R : Candidate) (j : Job) (m : Term) : Prop :=
  PendingExec r S F (fun v => ∃ d, Run r j d ∧ R d v) m

theorem PendingExec.shapeCongr {R m m'} (h : PendingExec r S F R m)
    (e : shape m' = shape m) : PendingExec r S F R m' := by
  intro i s k hs hk hS
  obtain ⟨j,hj⟩ := h i s k hs hk hS
  rcases hj with ⟨v,s',hv,hs',ht⟩ | ⟨u,hu,ht⟩
  · exact ⟨j,.inl ⟨v,s',hv,hs',ht.congr (by simp [applyC,shape,e]) rfl⟩⟩
  · exact ⟨j,.inr ⟨u,hu,ht.congr (by simp [applyC,shape,e]) rfl⟩⟩

theorem PendingExec.map {P Q m} (h : PendingExec r S F P m)
    (e : ∀ v, P v → Q v) : PendingExec r S F Q m := by
  intro i s k hs hk hS
  obtain ⟨j,hj⟩ := h i s k hs hk hS
  rcases hj with ⟨v,s',⟨w,hw,hV,hP⟩,hs',ht⟩ | he
  · exact ⟨j,.inl ⟨v,s',⟨w,hw,hV,e w hP⟩,hs',ht⟩⟩
  · exact ⟨j,.inr he⟩

theorem Comp.congr {R j m m'} (h : Comp r S F R j m)
    (e : shape m' = shape m) : Comp r S F R j m' := PendingExec.shapeCongr h e

theorem Comp.map {R T j l m} (h : Comp r S F R j m)
    (e : ∀ d, Run r j d → Run r l d) (e' : ∀ d v, R d v → T d v) :
    Comp r S F T l m :=
  PendingExec.map h (fun v ⟨d,hd,hv⟩ => ⟨d,e d hd,e' d v hv⟩)

theorem Comp.prepend {R j m m'} (h : Comp r S F R j m)
    (e : ∀ i, RunsTo r i m' i m) : Comp r S F R j m' := by
  intro i s k hs hk hS
  obtain ⟨l,hl⟩ := h i s k hs hk hS
  have ht := ((e i).appL s).appL k
  rcases hl with ⟨v,s',hv,hs',h⟩ | ⟨u,hu,h⟩
  · exact ⟨l,.inl ⟨v,s',hv,hs',ht.trans h⟩⟩
  · exact ⟨l,.inr ⟨u,hu,ht.trans h⟩⟩

def numeralCandidate : Candidate where
  holds d v := ∃ n, d = .num n ∧ ShapeNumValue n v
  shapeInvariant := fun ⟨n,hd,hv⟩ e => ⟨n,hd,hv.congr e⟩

def arrowCandidate (r : Nat → Nat) (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (P Q : Candidate) : Candidate where
  holds d f := ∀ x v, Value v → P x v → Comp r S F Q (.invoke d x) (.app f v)
  shapeInvariant h e := fun x v hv hp => (h x v hv hp).congr (by simp [shape,e])

theorem pendingShape {P : Candidate} {d t u} (h : Pending (P d) t)
    (e : shape u = shape t) : Pending (P d) u := by
  obtain ⟨v,hv,hV,hp⟩ := h
  obtain ⟨w,hw,ew⟩ := shapeSilent hv u e
  exact ⟨w,hw,shapeValue ew.symm hV,P.shapeInvariant hp ew⟩

def allCandidate (g j : Nat) (A : Obj Candidate j → Candidate) : Candidate where
  holds d v := if j ≤ g then ∀ x a, Pending ((A x) d) (.spec v a)
      else ∀ x, (A x) d v
  shapeInvariant := by
    intro d t u h e
    by_cases hj : j ≤ g
    · simp only [ite_eq_left hj] at h ⊢
      intro x a
      exact pendingShape (h x a) (by simp [shape,e])
    · simp only [ite_eq_right hj] at h ⊢
      intro x
      exact (A x).shapeInvariant (h x) e

def algebra (g : Nat) (r : Nat → Nat) (S : Nat → Term → Prop)
    (F : Nat → Term → Prop) : Alg Candidate where
  base := numeralCandidate
  arrow := arrowCandidate r S F
  forallR := allCandidate g
  ap _ f x := f x

theorem algebraStrict (g : Nat) (r : Nat → Nat) (S : Nat → Term → Prop)
    (F : Nat → Term → Prop) : Strict (algebra g r S F) := by intro _ _ _; rfl

/-- CPS unit: success at the unchanged prefix after private evaluation
of the represented value. -/
theorem compEta {R j d v} (hd : Run r j d) (h : Pending (R d) v) :
    Comp r S F R j (etaRaw v) := by
  intro i s k hs hk hS
  obtain ⟨w,hw,hV,hR⟩ := h
  refine ⟨i,.inl ⟨w,s,.introValue hV ⟨d,hd,hR⟩,.introValue hs hS,?_⟩⟩
  exact etaDispatch (.ofSilent hw) hV hs hk

theorem compBind {R T : Candidate} {j l : Job} {m f : Term}
    (hm : Comp r S F R j m)
    (hf : ∀ d v, Run r j d → Value v → R d v →
      ∃ j', Comp r S F T j' (.app f v) ∧
        (∀ x, Run r j' x → Run r l x)) :
    Comp r S F T l (bindRaw m f) := by
  apply pendingBind hm
  intro v hv e
  obtain ⟨d,hd,hR⟩ := e
  obtain ⟨j',hc,he⟩ := hf d v hd hv hR
  exact hc.map he (fun _ _ h => h)

theorem subShape {t u : Term} (e : shape t = shape u) (f : Nat → Term) :
    shape (t.sub f) = shape (u.sub f) := by simp only [shapeSub,e]

theorem etaRawSub (v : Term) (f : Nat → Term) :
    (etaRaw v).sub f = etaRaw (v.sub f) := by
  unfold etaRaw
  simp only [Term.sub,Term.upSub]
  rw [termSubLift,termSubLift]
  rfl

theorem kRawSub (v k : Term) (f : Nat → Term) :
    (kRaw v k).sub f = kRaw (v.sub f) (k.sub f) := by
  unfold kRaw
  simp only [Term.sub,Term.upSub]
  rw [termSubLift,termSubLift,termSubLift,termSubLift]
  rfl

theorem bindRawSub (m v : Term) (f : Nat → Term) :
    (bindRaw m v).sub f = bindRaw (m.sub f) (v.sub f) := by
  unfold bindRaw
  simp only [Term.sub,Term.upSub,kRawSub]
  rw [termSubLift,termSubLift,termSubLift,termSubLift]
  rfl

/-- Capture-avoiding application of an environment-substituted body
agrees with extending the environment by the new argument. -/
theorem lamEnvBeta (a : Ty) (t : Term) (env : Nat → Term) (v : Term) (hv : Value v)
    (r : Nat → Nat) (i : Nat) :
    RunsTo r i (.app ((Term.lam a t).sub env) v) i
      (t.sub (Aperture.Pure.extend v env)) := by
  refine ⟨_,betaTrace hv,?_⟩
  simp only [Term.plug,shapeSub,shapeSubSub]
  congr
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp_apply,Term.upSub,shapeRen,shapeSubRen,Aperture.Pure.extend]
    exact shapeSubId _

theorem specEnv {r : Nat → Nat} {i : Nat} (j : Kind) (t : Term) (a : Ty)
    (env : Nat → Term) :
    RunsTo r i (.spec ((Term.gen j t).sub env) a) i (t.sub env) := by
  refine ⟨_,typeBetaTrace,?_⟩
  rw [shapeTyPlug,shapeSub,shapeSub]
  apply congrArg (fun rho => (shape t).sub rho)
  funext n
  exact shapeTyRen _ _

#print axioms etaRawSub
#print axioms bindRawSub
#print axioms lamEnvBeta
#print axioms specEnv
#print axioms algebraStrict
#print axioms compEta
#print axioms compBind
end NativeQuery.AddressedCPSLogicalRelation
