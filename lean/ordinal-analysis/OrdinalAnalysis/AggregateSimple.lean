import OrdinalAnalysis.Aggregate
import OrdinalAnalysis.OperatorArithmetic

/-! The ordinary simple-type fragment of the aggregate operator algebra.
This semantic instance is deliberately restricted to proper order types,
arrows and the Orbit operator at each such state type; it does not
model the impredicative universal binder. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysis.Aggregate.Simple
universe u

inductive Ty where
  | order
  | arr (a b : Ty)
  deriving DecidableEq, Repr

def Sem : Ty → Type (u+1)
  | .order => RelationalOrder.{u}
  | .arr a b => Sem a → Sem b

/-- Actual order embeddings at base; pointwise witness-transforming
functions at arrows. The universe lift is bookkeeping, not a change
of the represented orders. -/
def Related : (t : Ty) → Sem.{u} t → Sem.{u} t → Type (u+1)
  | .order, a, b => ULift.{u+1,u} (RelationalEmbedding a b)
  | .arr a b, f, g =>
    (x y : Sem a) → Related a x y → Related b (f x) (g y)

def join : (t : Ty) → Sem.{u} t → Sem.{u} t → Sem.{u} t
  | .order, a, b => RelationalOrder.addition a b
  | .arr a b, f, g => fun x : Sem a => join b (f x) (g x)

def joinLeft : (t : Ty) → (a p q : Sem.{u} t) →
    Related t a p → Related t a (join t p q)
  | .order, _a, p, q, h => ⟨RelationalEmbedding.comp h.down (RelationalOrder.additionLeft p q)⟩
  | .arr _a b, f, p, q, h =>
    fun x y hx => joinLeft b (f x) (p y) (q y) (h x y hx)

def joinRight : (t : Ty) → (a p q : Sem.{u} t) →
    Related t a q → Related t a (join t p q)
  | .order, _a, p, q, h => ⟨RelationalEmbedding.comp h.down (RelationalOrder.additionRight p q)⟩
  | .arr _a b, f, p, q, h =>
    fun x y hx => joinRight b (f x) (p y) (q y) (h x y hx)

def zero : Sem.{u} .order := RelationalOrder.finite 0
def one : Sem.{u} .order := RelationalOrder.singleton

def plus : Sem.{u} (.arr .order (.arr .order .order)) := RelationalOrder.addition

def product : Sem.{u} (.arr .order (.arr .order .order)) := RelationalOrder.multiplication

def exp : Sem.{u} (.arr .order .order) := RelationalOrder.exponentWords

/-- Actual ordinary countable ordered sum of observed finite iterates,
with one final marker in each summand. No rank or query interpretation. -/
def orbitAt {A : Type (u+1)} (x : A) (f : A → A) : Nat → A
  | 0 => x
  | n+1 => f (orbitAt x f n)

def orbitTy (a : Ty) : Ty :=
  .arr a (.arr (.arr a a) (.arr (.arr a .order) .order))

def orbit (a : Ty) : Sem.{u} (orbitTy a) :=
  fun (s : Sem a) (f : Sem a→Sem a) (p : Sem a→RelationalOrder.{u}) =>
    RelationalOrder.indexedSum RelationalOrder.natural
      (fun i => RelationalOrder.addition (p (orbitAt s f i.down)) RelationalOrder.singleton)

def zeroRelated : Related.{u} .order zero zero := ⟨RelationalEmbedding.id _⟩

def oneRelated : Related.{u} .order one one := ⟨RelationalEmbedding.id _⟩

def plusRelated : Related.{u} _ plus plus :=
  fun _ _ h _ _ k => ⟨RelationalOrder.additionMap h.down k.down⟩

def productRelated : Related.{u} _ product product :=
  fun _ _ h _ _ k => ⟨RelationalOrder.multiplicationMap h.down k.down⟩

def expRelated : Related.{u} _ exp exp :=
  fun _ _ h => ⟨RelationalOrder.exponentMap h.down⟩

def orbitIterRelated (a : Ty) (s t : Sem.{u} a) (f g : Sem a→Sem a)
    (hs : Related a s t) (hf : Related (.arr a a) f g) :
    (n : Nat) → Related a (orbitAt s f n) (orbitAt t g n)
  | 0 => hs
  | n+1 => hf _ _ (orbitIterRelated a s t f g hs hf n)

def orbitRelated (a : Ty) : Related.{u} (orbitTy a) (orbit a) (orbit a) :=
  fun s t hs f g hf _p _q hp =>
    ⟨RelationalOrder.indexedMap (fun i =>
      RelationalOrder.additionMap
        (hp _ _ (orbitIterRelated a s t f g hs hf i.down)).down
        (RelationalEmbedding.id _))⟩

/-- Every semantic value in the subfragment of total well-order
operators preserves the indicated well-order relation. -/
def Valid : (t : Ty) → Sem.{u} t → Prop
  | .order, A => WellFounded A.lt
  | .arr a b, f => ∀ x, Valid a x → Valid b (f x)

theorem joinValid (a : Ty) (p q : Sem.{u} a) (hp : Valid a p) (hq : Valid a q) :
    Valid a (join a p q) := by
  induction a with
  | order => exact RelationalOrder.addition_wf hp hq
  | arr a b _ ih =>
    exact fun x hx => ih (p x) (q x) (hp x hx) (hq x hx)

theorem orbitValid (a : Ty) : Valid.{u} (orbitTy a) (orbit a) := by
  intro s hs f hf p hp
  have hiter : ∀ n, Valid a (orbitAt s f n) := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact hf _ ih
  exact RelationalOrder.indexedSum_wf RelationalOrder.natural_wf
    (fun i => RelationalOrder.addition_wf (hp _ (hiter i.down)) RelationalOrder.singleton_wf)

structure Signature where
  context : List Ty
  result : Ty
  deriving DecidableEq, Repr

/-- Intrinsically typed simple operator formation rules. Orbit is
specialized at each mathematical state type; no source proof or
query transition is a rule. -/
inductive Rule : Signature → Type where
  | var {Γ : List Ty} (i : Fin Γ.length) : Rule ⟨Γ,Γ.get i⟩
  | zero (Γ : List Ty) : Rule ⟨Γ,.order⟩
  | one (Γ : List Ty) : Rule ⟨Γ,.order⟩
  | plus (Γ : List Ty) : Rule ⟨Γ,.arr .order (.arr .order .order)⟩
  | product (Γ : List Ty) : Rule ⟨Γ,.arr .order (.arr .order .order)⟩
  | exp (Γ : List Ty) : Rule ⟨Γ,.arr .order .order⟩
  | orbit (Γ : List Ty) (a : Ty) : Rule ⟨Γ,orbitTy a⟩
  | lam (Γ : List Ty) (a b : Ty) : Rule ⟨Γ,.arr a b⟩
  | app (Γ : List Ty) (a b : Ty) : Rule ⟨Γ,b⟩

def arity {s : Signature} : Rule s → Nat
  | .lam .. => 1
  | .app .. => 2
  | _ => 0

def premise {s : Signature} : (r : Rule s) → Fin (arity r) → Signature
  | .var _, i => Fin.elim0 i
  | .zero _, i => Fin.elim0 i
  | .one _, i => Fin.elim0 i
  | .plus _, i => Fin.elim0 i
  | .product _, i => Fin.elim0 i
  | .exp _, i => Fin.elim0 i
  | .orbit _ _, i => Fin.elim0 i
  | .lam Γ a b, _ => ⟨a::Γ,b⟩
  | .app Γ a b, i => if i.val=0 then ⟨Γ,.arr a b⟩ else ⟨Γ,a⟩

def typePool : Nat → List Ty
  | 0 => [.order]
  | n+1 => let p := typePool n
    p ++ (p.flatMap fun a=>p.map (Ty.arr a))

theorem typePoolStep {n : Nat} {a : Ty} (h : a ∈ typePool n) : a ∈ typePool (n+1) := by
  simp [typePool,h]

theorem typePoolMono {n m : Nat} (h : n≤m) {a : Ty} (ha : a ∈ typePool n) :
    a ∈ typePool m := by
  induction h with
  | refl => exact ha
  | step _ ih => exact typePoolStep ih

theorem typePoolCovers (a : Ty) : ∃ n, a∈typePool n := by
  induction a with
  | order => exact ⟨0,by simp [typePool]⟩
  | arr a b ih₁ ih₂ =>
    obtain ⟨n,hn⟩ := ih₁
    obtain ⟨m,hm⟩ := ih₂
    let k := max n m
    have ha := typePoolMono (Nat.le_max_left n m) hn
    have hb := typePoolMono (Nat.le_max_right n m) hm
    refine ⟨k+1,?_⟩
    simp [typePool,k,ha,hb]

def matchRule {Γ : List Ty} {a : Ty} (r : Rule ⟨Γ,a⟩) (b : Ty) : Option (Rule ⟨Γ,b⟩) :=
  if h : a=b then some (h ▸ r) else none

theorem matchRule_self {Γ : List Ty} {a : Ty} (r : Rule ⟨Γ,a⟩) :
    matchRule r a = some r := by simp [matchRule]

def lambdaCandidates (Γ : List Ty) : (t : Ty) → List (Rule ⟨Γ,t⟩)
  | .arr a b => [Rule.lam Γ a b]
  | .order => []

def candidates (b : Nat) (s : Signature) : List (Rule s) :=
  (List.finRange s.context.length).filterMap (fun i=>matchRule (Rule.var i) s.result) ++
  ([matchRule (Rule.zero s.context) s.result, matchRule (Rule.one s.context) s.result,
    matchRule (Rule.plus s.context) s.result, matchRule (Rule.product s.context) s.result,
    matchRule (Rule.exp s.context) s.result]).filterMap id ++
  ((typePool b).filterMap (fun a=>matchRule (Rule.orbit s.context a) s.result)) ++
  lambdaCandidates s.context s.result ++
  (typePool b).map (fun a=>Rule.app s.context a s.result)

def alternatives (b : Nat) (s : Signature) : List (Rule s) :=
  (List.range (b+1)).flatMap (fun j=>candidates j s)

def formation : Aggregate.Formation Signature where
  Rule := Rule
  arity := @arity
  premise := @premise
  alternatives := alternatives

theorem candidatesCovers {s : Signature} (r : Rule s) : ∃ b, r ∈ candidates b s := by
  cases r with
  | var i =>
    refine ⟨0,?_⟩
    simp only [candidates,List.mem_append,List.mem_filterMap,List.mem_finRange,true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i,matchRule_self _⟩)))
  | zero Γ => exact ⟨0,by simp [candidates,matchRule_self]⟩
  | one Γ => exact ⟨0,by simp [candidates,matchRule_self]⟩
  | plus Γ => exact ⟨0,by simp [candidates,matchRule_self]⟩
  | product Γ => exact ⟨0,by simp [candidates,matchRule_self]⟩
  | exp Γ => exact ⟨0,by simp [candidates,matchRule_self]⟩
  | orbit Γ a =>
    obtain ⟨b,hb⟩ := typePoolCovers a
    refine ⟨b,?_⟩
    simp only [candidates,List.mem_append,List.mem_filterMap]
    exact Or.inl (Or.inl (Or.inr ⟨a,hb,matchRule_self _⟩))
  | lam Γ a b => exact ⟨0,by simp [candidates,lambdaCandidates]⟩
  | app Γ a b =>
    obtain ⟨n,hn⟩ := typePoolCovers a
    exact ⟨n,by simp [candidates,hn]⟩

theorem poolCoverage : Aggregate.PoolCoverage formation := by
  constructor
  · intro b c h s r hr
    change r ∈ alternatives b s at hr
    change r ∈ alternatives c s
    obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hr
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr
      (Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.succ_le_succ h)),hr⟩
  · intro s r
    obtain ⟨b,hb⟩ := candidatesCovers r
    exact ⟨b,List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_self _),hb⟩⟩

def Env (Γ : List Ty) : Type (u+1) :=
  (i : Fin Γ.length) → Sem.{u} (Γ.get i)

def EnvRelated {Γ : List Ty} (e p : Env.{u} Γ) : Type (u+1) :=
  (i : Fin Γ.length) → Related (Γ.get i) (e i) (p i)

def EnvValid {Γ : List Ty} (e : Env.{u} Γ) : Prop :=
  ∀ i, Valid (Γ.get i) (e i)

def extend {Γ : List Ty} {a : Ty} (x : Sem.{u} a) (e : Env Γ) : Env (a::Γ) :=
  Fin.cases x e

def extendRelated {Γ : List Ty} {a : Ty} {x y : Sem.{u} a}
    {e p : Env Γ} (h : Related a x y) (hr : EnvRelated e p) :
    EnvRelated (extend x e) (extend y p) := Fin.cases h hr

theorem extendValid {Γ : List Ty} {a : Ty} {x : Sem.{u} a} {e : Env Γ}
    (hx : Valid a x) (he : EnvValid e) : EnvValid (extend x e) :=
  Fin.cases hx he

def OpenSem (s : Signature) : Type (u+1) := Env.{u} s.context → Sem s.result

def OpenRelated (s : Signature) (f p : OpenSem.{u} s) : Type (u+1) :=
  (e a : Env s.context) → EnvRelated e a → Related s.result (f e) (p a)

def OpenValid (s : Signature) (f : OpenSem.{u} s) : Prop :=
  ∀ e, EnvValid e → Valid s.result (f e)

def applyRule {s : Signature} : (r : Rule s) →
    ((i : Fin (arity r)) → OpenSem.{u} (premise r i)) → OpenSem s
  | .var i, _ => fun e=>e i
  | .zero _, _ => fun _=>zero
  | .one _, _ => fun _=>one
  | .plus _, _ => fun _=>plus
  | .product _, _ => fun _=>product
  | .exp _, _ => fun _=>exp
  | .orbit _ a, _ => fun _=>orbit a
  | .lam _ a _, cs => fun e (x : Sem a)=>cs ⟨0,by simp [arity]⟩ (extend x e)
  | .app _ _ _, cs => fun e=>cs ⟨0,by simp [arity]⟩ e (cs ⟨1,by simp [arity]⟩ e)

def ruleRelated {s : Signature} (r : Rule s)
    (f p : (i : Fin (arity r)) → OpenSem.{u} (premise r i))
    (h : ∀ i, OpenRelated (premise r i) (f i) (p i)) :
    OpenRelated s (applyRule r f) (applyRule r p) := by
  cases r with
  | var i => exact fun _ _ he=>he i
  | zero => exact fun _ _ _=>zeroRelated
  | one => exact fun _ _ _=>oneRelated
  | plus => exact fun _ _ _=>plusRelated
  | product => exact fun _ _ _=>productRelated
  | exp => exact fun _ _ _=>expRelated
  | orbit _ a => exact fun _ _ _=>orbitRelated a
  | lam Γ a b =>
    exact fun e p hp x y hx=>h ⟨0,by simp [arity]⟩ (extend x e) (extend y p) (extendRelated hx hp)
  | app Γ a b =>
    exact fun e p hp=>h ⟨0,by simp [arity]⟩ e p hp _ _ (h ⟨1,by simp [arity]⟩ e p hp)

theorem ruleValid {s : Signature} (r : Rule s)
    (f : (i : Fin (arity r)) → OpenSem.{u} (premise r i))
    (h : ∀ i, OpenValid (premise r i) (f i)) :
    OpenValid s (applyRule r f) := by
  cases r with
  | var i => exact fun _ he=>he i
  | zero => exact fun _ _=>InvImage.wf (fun (x : ULift (Fin 0))=>x.down.val) Nat.lt_wfRel.wf
  | one => exact fun _ _=>RelationalOrder.singleton_wf
  | plus => exact fun _ _ _ hx _ hy=>RelationalOrder.addition_wf hx hy
  | product => exact fun _ _ _ hx _ hy=>RelationalOrder.multiplication_wf hx hy
  | exp => exact fun _ _ _ hx=>RelationalOrder.exponentWords_wf hx
  | orbit _ a => exact fun _ _=>orbitValid a
  | lam Γ a b =>
    exact fun e he x hx=>h ⟨0,by simp [arity]⟩ (extend x e) (extendValid hx he)
  | app Γ a b =>
    exact fun e he=>h ⟨0,by simp [arity]⟩ e he _ (h ⟨1,by simp [arity]⟩ e he)

def algebra : Aggregate.Algebra.{0,0,u+1,u+1,u+1} formation where
  Source := OpenSem
  Potential := OpenSem
  source := @applyRule
  potential := @applyRule
  join s f g e := join s.result (f e) (g e)
  Related := OpenRelated
  relatedRule := @ruleRelated
  relatedLeft s _a p q h e v hv := joinLeft s.result _ (p v) (q v) (h e v hv)
  relatedRight s _a p q h e v hv := joinRight s.result _ (p v) (q v) (h e v hv)

def root : Signature := ⟨[],.order⟩
def emptyEnv : Env.{u} [] := fun i=>Fin.elim0 i

def emptyRelated : EnvRelated (emptyEnv.{u}) emptyEnv := fun i=>Fin.elim0 i

/-- Actual aggregate order generation for the full simply typed
order/arrow/Orbit formation sublanguage, with genuine order embeddings
rather than the syntax adapter's unit witness. This host-level model
does not include the impredicative universal types. -/
noncomputable def generation :
    Capability.Notation.AggregateOperatorGeneration algebra.{0} root
      (Aggregate.Tree formation root) (algebra.evaluateTree)
      (fun f=>f emptyEnv) (fun f=>f emptyEnv) where
  locate := Aggregate.Algebra.chooseStage poolCoverage
  evaluation := algebra.chooseStage_eval poolCoverage
  embedding _ _ h := (h emptyEnv emptyEnv emptyRelated).down

/-- A successful dependent option product retains exactly its
component values. -/
theorem collectExact {n : Nat} {D : Fin n → Type u}
    {xs : (i : Fin n) → Option (D i)} {v : (i : Fin n) → D i}
    (h : Aggregate.collect xs = some v) : ∀ i, xs i = some (v i) := by
  induction n with
  | zero => exact fun i=>Fin.elim0 i
  | succ n ih =>
    cases h0 : xs 0 with
    | none => simp [Aggregate.collect, h0] at h
    | some a =>
      cases ht : Aggregate.collect (fun i : Fin n=>xs i.succ) with
      | none => simp [Aggregate.collect,h0,ht] at h
      | some tail =>
        simp only [Aggregate.collect,h0,ht,Option.some.injEq] at h
        subst v
        exact Fin.cases h0 (ih ht)

theorem foldValid {A : Type u} (join : A→A→A) (P : A→Prop)
    (hj : ∀ a b, P a → P b → P (join a b))
    (xs : List (Option A)) (hs : ∀ o∈xs, ∀ a, o=some a → P a)
    {p : A} (h : Aggregate.fold join xs = some p) : P p := by
  induction xs generalizing p with
  | nil => simp [Aggregate.fold] at h
  | cons x xs ih =>
    have hr : ∀ a, Aggregate.fold join xs = some a → P a :=
      fun a e=>ih (fun o ho=>hs o (List.mem_cons_of_mem _ ho)) e
    cases x with
    | none => exact hr p h
    | some a =>
      cases e : Aggregate.fold join xs with
      | none =>
        simp only [Aggregate.fold,e,Aggregate.merge,Option.some.injEq] at h
        subst p
        exact hs _ (by simp) a rfl
      | some b =>
        simp only [Aggregate.fold,e,Aggregate.merge,Option.some.injEq] at h
        subst p
        exact hj _ _ (hs _ (by simp) a rfl) (hr _ e)

theorem synthValid (b n : Nat) (s : Signature) {p : OpenSem.{u} s}
    (h : algebra.synth b n s = some p) : OpenValid s p := by
  induction n generalizing s p with
  | zero => simp [Aggregate.Algebra.synth] at h
  | succ n ih =>
    unfold Aggregate.Algebra.synth at h
    apply foldValid _ (OpenValid s) (fun a b ha hb e he =>
      joinValid s.result (a e) (b e) (ha e he) (hb e he)) _ _ h
    intro o ho a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ho
    change Rule s at r
    let xs : (i : Fin (arity r)) → Option (OpenSem (premise r i)) :=
      fun i => algebra.synth b n (premise r i)
    change (Option.map (applyRule r) (Aggregate.collect xs)) = some a at ha
    cases e : Aggregate.collect xs with
    | none =>
      rw [e] at ha
      contradiction
    | some args =>
      rw [e] at ha
      cases ha
      exact ruleValid r args (fun i => ih _ (collectExact e i))

theorem stageWF (b : Nat) :
    WellFounded (Aggregate.stageOrder algebra.{0} root (fun f=>f emptyEnv) b).lt := by
  unfold Aggregate.stageOrder
  split
  next => exact InvImage.wf (fun (x : ULift (Fin 0))=>x.down.val) Nat.lt_wfRel.wf
  next p hp =>
    exact synthValid.{0} b b root hp emptyEnv (fun i=>Fin.elim0 i)

theorem fullWF :
    WellFounded (Aggregate.full algebra.{0} root (fun f=>f emptyEnv)).lt := by
  apply RelationalOrder.indexedSum_wf RelationalOrder.natural_wf
  intro i
  apply RelationalOrder.addition_wf
  · exact stageWF i.down
  · exact RelationalOrder.singleton_wf

#print axioms synthValid
#print axioms fullWF
#print axioms generation
#print axioms ruleRelated
#print axioms ruleValid
#print axioms joinLeft
#print axioms joinRight
#print axioms orbitRelated
#print axioms orbitValid
end OrdinalAnalysis.Aggregate.Simple
