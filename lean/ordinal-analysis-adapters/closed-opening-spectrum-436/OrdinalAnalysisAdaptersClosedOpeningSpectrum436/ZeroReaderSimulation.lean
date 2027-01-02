import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderDenotation

namespace ParameterFreeReaders.ZeroReader
open Aperture Aperture.Tree Aperture.InfinitaryTyped
open ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Actual numerical query tree at a source configuration, not a
surrogate evaluation relation. -/
noncomputable abbrev QTree (op : Op) {c : Config} (h : Acc (Step op) c) := actualQueryTree op h

def KRel {D : Type} (op : Op) (R : Value→D→Prop) (k : Stack) (K : D→Tree Nat) : Prop :=
  ∀ v x, R v x → ∀ h : Acc (Step op) (.ret v k), QTree op h ≼ K x

def CRel {D : Type} (op : Op) (R : Value→D→Prop) (t : ParameterFreeReaders.Term) (e : List Value)
    (F : (D→Tree Nat)→Tree Nat) : Prop :=
  ∀ k K, KRel op R k K → ∀ h : Acc (Step op) (.eval t e k), QTree op h ≼ F K

def VRel (op : Op) : (A : SimpleTy) → Value→VD A→Prop
  | .nat, v,_ => ∃ n,v=.num n
  | .arr A B,v,F=>∃ t e,v=.lam t e ∧ ∀ x y,VRel op A x y → CRel op (VRel op B) t (x::e) (F y)

def EnvRel (op : Op) (Γ : List SimpleTy) (e : List Value) (η : Env (Γ.map valTy)) : Prop :=
  ∀ (i : Nat) (A : SimpleTy) (h : Γ[i]?=some A),
    ∃v, e[i]?=some v ∧ VRel op A v (η (simpleVar h))

theorem envRelCons {op Γ e η A v x} (he : EnvRel op Γ e η) (hv : VRel op A v x) :
    EnvRel op (A::Γ) (v::e) (Env.cons (a:=valTy A) η x) := by
  intro i B h
  cases i with
  | zero=>simp at h;subst B;exact ⟨v,rfl,hv⟩
  | succ i=>
    obtain ⟨w,hw,hr⟩:=he i B h
    exact ⟨w,hw,hr⟩

theorem privateStepExact {op c d} (h : Step op d c) (hd : isDraw c=false) :
    privateNext op c=some d := by
  cases h <;> simp_all [isDraw,privateNext]

theorem quietTree {op c d} (h : Acc (Step op) c) (hs : Step op d c)
    (hd : isDraw c=false) : QTree op h=QTree op (h.inv hs) :=
  queryTreePrivate op h hd (privateStepExact hs hd)

theorem quietBelow {op c d} (h : Acc (Step op) c) (hs : Step op d c)
    (hd : isDraw c=false) {u : Tree Nat} (hu : QTree op (h.inv hs)≼u) :
    QTree op h≼u := (quietTree h hs hd).symm ▸ hu

theorem callRel {op A B f x F y k K}
    (hf : VRel op (.arr A B) f F) (hx : VRel op A x y) (hk : KRel op (VRel op B) k K)
    (h : Acc (Step op) (.call f x k)) : QTree op h≼F y K := by
  obtain ⟨t,e,rfl,body⟩:=hf
  exact quietBelow h Step.beta rfl (body x y hx k K hk (h.inv Step.beta))

theorem loopRel {op A f z F x k K}
    (hf : VRel op (.arr .nat (.arr A A)) f F) (hz : VRel op A z x)
    (hk : KRel op (VRel op A) k K) (i n : Nat)
    (h : Acc (Step op) (.loop i n z f k)) :
    QTree op h≼iterD n F x K := by
  induction n generalizing i z x with
  | zero=>exact quietBelow h Step.loopZero rfl (hk z x hz (h.inv Step.loopZero))
  | succ n ih=>
    apply quietBelow h Step.loopSucc rfl
    apply callRel hf (show VRel op .nat (.num i) Tree.leaf from ⟨i,rfl⟩) _ (h.inv Step.loopSucc)
    intro g G hg ha
    apply quietBelow ha Step.loopAt rfl
    apply callRel hg hz _ (ha.inv Step.loopAt)
    intro w y hw hb
    exact quietBelow hb Step.loopNext rfl (ih hw (i+1) (hb.inv Step.loopNext))

/-- Soundness against every source configuration accessible under the
literal original Step relation. The choice nodes added by Rec only
enlarge its tree; the selected branch uses the evaluated numeral. -/
theorem fundamentalCover {Γ t A} (d : SimpleTyped Γ t A) (op : Op)
    (e : List Value) (η : Env (Γ.map valTy)) (he : EnvRel op Γ e η) :
    CRel op (VRel op A) t e ((compile d).eval η) := by
  induction d generalizing e with
  | var lookup =>
    obtain ⟨v,hv,hr⟩:=he _ _ lookup
    intro k K hk h
    change QTree op h≼(retT (.var (simpleVar lookup))).eval η K
    rw [evalRet]
    exact quietBelow h (Step.var hv) rfl (hk v _ hr (h.inv (Step.var hv)))
  | num n=>
    intro k K hk h
    change QTree op h≼(retT (A:=.nat) .leaf).eval η K
    rw [evalRet]
    exact quietBelow h Step.num rfl (hk _ _ ⟨n,rfl⟩ (h.inv Step.num))
  | draw =>
    intro k K hk h
    change QTree op h≼drawT.eval η K
    rw [evalDraw]
    change actualQueryTree op h≼_
    rw [queryTreeDraw op h rfl]
    intro n
    exact ⟨n,hk (.num n) .leaf ⟨n,rfl⟩ _⟩
  | lam d ih=>
    intro k K hk h
    change QTree op h≼(retT (.lam (compile d))).eval η K
    rw [evalRet]
    apply quietBelow h Step.lam rfl
    apply hk _ _ _ (h.inv Step.lam)
    refine ⟨_,_,rfl,?_⟩
    intro x y hxy
    exact ih (x::e) (Env.cons η y) (envRelCons he hxy)
  | app df dx ihf ihx =>
    intro k K hk h
    change QTree op h≼(bindT (compile df) (bindT (compile dx).weaken
      (.app (.var (.succ .zero)) (.var .zero)))).eval η K
    simp only [evalBind,evalWeaken]
    apply quietBelow h Step.app rfl
    apply ihf e η he _ _ _ (h.inv Step.app)
    intro f F hf ha
    apply quietBelow ha Step.argument rfl
    apply ihx e η he _ _ _ (ha.inv Step.argument)
    intro x X hx hb
    apply quietBelow hb Step.function rfl
    exact callRel hf hx hk (hb.inv Step.function)
  | prim dt du iht ihu =>
    intro k K hk h
    change QTree op h≼(bindT (compile dt) (bindT (compile du).weaken (retT (A:=.nat) .leaf))).eval η K
    simp only [evalBind,evalWeaken,evalRet]
    apply quietBelow h Step.prim rfl
    apply iht e η he _ _ _ (h.inv Step.prim)
    intro a A ha h₁
    obtain ⟨n,rfl⟩:=ha
    apply quietBelow h₁ Step.primLeft rfl
    apply ihu e η he _ _ _ (h₁.inv Step.primLeft)
    intro b B hb h₂
    obtain ⟨m,rfl⟩:=hb
    exact quietBelow h₂ Step.primRight rfl (hk _ _ ⟨_,rfl⟩ (h₂.inv Step.primRight))
  | recur dn dz ds ihn ihz ihs =>
    intro k K hk h
    change QTree op h≼(bindT (compile dn) (bindT (compile dz).weaken
      (bindT (compile ds).weaken.weaken (chooseT .zero (.succ .zero))))).eval η K
    simp only [evalBind,evalWeaken,evalChoose]
    apply quietBelow h Step.recur rfl
    apply ihn e η he _ _ _ (h.inv Step.recur)
    intro n N hn h₁
    obtain ⟨j,rfl⟩:=hn
    apply quietBelow h₁ Step.recCount rfl
    apply ihz e η he _ _ _ (h₁.inv Step.recCount)
    intro z Z hz h₂
    apply quietBelow h₂ Step.recBase rfl
    apply ihs e η he _ _ _ (h₂.inv Step.recBase)
    intro s S hs h₃
    apply quietBelow h₃ Step.recStep rfl
    change QTree op (h₃.inv Step.recStep)≼Tree.node (fun n=>iterD n S Z K)
    exact Tree.trans (loopRel hs hz hk 0 j (h₃.inv Step.recStep)) (Tree.child (fun n=>iterD n S Z K) j)

theorem actualSourceCover {t} (d : SimpleTyped [] t .nat) (op : Op)
    (h : Acc (Step op) (.eval t [] .done)) :
    actualQueryTree op h≼(rootT d).eval emptyEnv := by
  have he : EnvRel op [] [] emptyEnv := by intro i A h;cases h
  have hk : KRel op (VRel op .nat) .done (fun _=>Tree.leaf) := by
    intro v x hv ha
    change actualQueryTree op ha≼Tree.leaf
    rw [queryTreeDone]
    trivial
  exact fundamentalCover d op [] emptyEnv he .done _ hk h

#print axioms fundamentalCover
#print axioms actualSourceCover
end ParameterFreeReaders.ZeroReader
