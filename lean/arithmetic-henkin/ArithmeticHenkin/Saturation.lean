import L2Logic.CodedSyntaxDecode
import L2Logic.AlphaEquivalence
import L2Logic.ArithmeticContext
import ArithmeticHenkin.LogicalDiagram

/-! Construct an arithmetic Henkin diagram using the *actual* contextual
ACA0 derivation predicate. We do not require a full second-order model;
only numerical witnesses are introduced. Consistency is with respect to
the original proof calculus, not a semantic surrogate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.CodedOmega PALogic.PAControls
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context

variable (T : Form→Prop)
def Cons (Γ:List Form):Prop:=¬D T Γ Form.bot

variable {T}
theorem contradiction {Γ:List Form}{p:Form}(a:D T Γ p)(b:D T Γ (.neg p)):
    D T Γ Form.bot:=mp (mp ((under T Γ).ex_falso _ _) b) a

theorem deny {Γ:List Form}{p:Form}(h:D T (Γ++[p]) Form.bot):D T Γ (.neg p):=by
  have nbot:D T Γ (.neg Form.bot):=mp ((under T Γ).dni Form.top) (eqRefl _)
  exact mp ((under T Γ).contrapos (introImp h)) nbot
theorem fromDeny {Γ:List Form}{p:Form}(h:D T (Γ++[.neg p]) Form.bot):D T Γ p:=
  mp ((under T Γ).dne _) (deny h)

theorem consNeg {Γ:List Form}(h:Cons T Γ)(p:Form)
    (n:¬Cons T (Γ++[p])):Cons T (Γ++[.neg p]):=by
  intro bad
  exact h (contradiction (fromDeny bad) (deny (Classical.byContradiction n)))

theorem witnessCons {Γ:List Form}{x y:Nat}{p:Form}
    (h:Cons T Γ)(n:D T Γ (.neg (.all0 x p)))
    (xy:x≠y)(fresh:y∉p.freeNumVars)(nb:y∉boundNums p)
    (fΓ:∀ a∈Γ,y∉a.freeNumVars):
    Cons T (Γ++[.neg (p.subst0 x (.var y))]):=by
  intro bad
  have hq:=gen0 (fromDeny bad) fΓ
  have rule: D T [] (.imp (.all0 y (p.subst0 x (.var y))) (.all0 x p)):=
    (all0RenameShadow (T:=T) xy fresh nb).2
  exact h (contradiction (mp (weaken rule (by simp)) hq) n)

def names (Γ:List Form)(x:Nat)(p:Form):List Nat:=
  x::(p.freeNumVars++boundNums p++Γ.flatMap Form.freeNumVars)
def witnessName (Γ:List Form)(x:Nat)(p:Form):Nat:=freshVar (names Γ x p)

theorem witnessFacts (Γ:List Form)(x:Nat)(p:Form):
    let y:=witnessName Γ x p
    x≠y ∧ y∉p.freeNumVars ∧ y∉boundNums p ∧ ∀ a∈Γ,y∉a.freeNumVars:=by
  let y:=witnessName Γ x p
  have h:y∉names Γ x p:=freshVar_not_mem _
  refine ⟨?_,?_,?_,?_⟩
  · intro e;apply h
    exact List.mem_cons.mpr (.inl e.symm)
  · intro e;apply h
    exact List.mem_cons.mpr (.inr (List.mem_append_left _ (List.mem_append_left _ e)))
  · intro e;apply h
    exact List.mem_cons.mpr (.inr (List.mem_append_left _ (List.mem_append_right _ e)))
  · intro a ha e;apply h
    have eq:y∈Γ.flatMap Form.freeNumVars:=List.mem_flatMap.mpr ⟨a,ha,e⟩
    simp [names,eq]

noncomputable def extend (T : Form→Prop) (Γ:List Form)(p:Form):List Form:=by
  classical
  exact if Cons T (Γ++[p]) then Γ++[p] else
    match p with
    | .all0 x q =>
      let Δ:=Γ++[.neg (.all0 x q)]
      Δ++[.neg (q.subst0 x (.var (witnessName Δ x q)))]
    | _=>Γ++[.neg p]

theorem extendCons {Γ:List Form}(h:Cons T Γ)(p:Form):Cons T (extend T Γ p):=by
  classical
  unfold extend
  split
  · assumption
  · rename_i n
    cases p with
    | all0 x q=>
      let Δ:=Γ++[.neg (.all0 x q)]
      have f:=witnessFacts Δ x q
      exact witnessCons (consNeg h _ n) (hyp (by simp)) f.1 f.2.1 f.2.2.1 f.2.2.2
    | _=>exact consNeg h _ n

theorem extendInclusion {Γ:List Form}{p q:Form}(h:q∈Γ):q∈extend T Γ p:=by
  classical
  unfold extend
  split
  · simp [h]
  · cases p <;> simp [h]

theorem extendDecide (Γ:List Form)(p:Form):p∈extend T Γ p∨Form.neg p∈extend T Γ p:=by
  classical
  unfold extend
  split
  · exact .inl (by simp)
  · cases p <;> exact .inr (by simp)

def schedule (n:Nat):Form:=
  let p:=unpair n
  (readForm p.1 p.2).getD Form.top
theorem scheduleSurj (p:Form):schedule (pair (formHeight p) (formCode p))=p:=by
  unfold schedule
  rw [unpair_pair]
  dsimp only
  rw [readForm_code _ _ (Nat.le_refl _)]
  rfl

structure Seed (T : Form→Prop) where
  context:List Form
  consistent:Cons T context
namespace Seed
variable (s:Seed T)

noncomputable def stage : Nat→List Form
  | 0=>s.context
  | n+1=>extend T (stage n) (schedule n)
theorem stageCons (n:Nat):Cons T (s.stage n):=by
  induction n with
  | zero=>exact s.consistent
  | succ n ih=>exact extendCons ih _
theorem stageNext (n:Nat){p:Form}(h:p∈s.stage n):p∈s.stage (n+1):=extendInclusion h
theorem stageInclude {n m:Nat}(h:n≤m){p:Form}(hp:p∈s.stage n):p∈s.stage m:=by
  induction h with
  | refl=>exact hp
  | step _ ih=>exact s.stageNext _ ih

def Has (p:Form):Prop:=∃ n,D T (s.stage n) p
theorem hasProof {p:Form}(d:D T [] p):s.Has p:=⟨0,weaken d (by simp)⟩
theorem hasHyp {p:Form}{n:Nat}(h:p∈s.stage n):s.Has p:=⟨n,hyp h⟩
theorem noBot:¬s.Has Form.bot:=by
  rintro ⟨n,d⟩
  exact s.stageCons n d
theorem hasMp {p q:Form}(h:s.Has (.imp p q))(a:s.Has p):s.Has q:=by
  obtain ⟨n,d⟩:=h;obtain ⟨m,e⟩:=a
  exact ⟨max n m,mp (weaken d (fun _ e=>s.stageInclude (Nat.le_max_left n m) e))
      (weaken e (fun _ e=>s.stageInclude (Nat.le_max_right n m) e))⟩
theorem hasClash {p:Form}(h:s.Has p)(n:s.Has (.neg p)):False:=
  s.noBot (s.hasMp (s.hasMp (s.hasProof ((under T []).ex_falso p Form.bot)) n) h)
theorem hasDecide (p:Form):s.Has p∨s.Has (.neg p):=by
  let n:=pair (formHeight p) (formCode p)
  have eq:schedule n=p:=scheduleSurj p
  have h:=extendDecide (T:=T) (s.stage n) (schedule n)
  rw [eq] at h
  rcases h with a|a
  · exact .inl (s.hasHyp (n:=n+1) (by change _∈extend T (s.stage n) (schedule n);rw [eq];exact a))
  · exact .inr (s.hasHyp (n:=n+1) (by change _∈extend T (s.stage n) (schedule n);rw [eq];exact a))
theorem hasNeg (p:Form):s.Has (.neg p)↔¬s.Has p:=
  ⟨fun n p=>s.hasClash p n,fun n=>(s.hasDecide p).resolve_left n⟩

theorem hasImp (p q:Form):s.Has (.imp p q)↔(s.Has p→s.Has q):=by
  refine ⟨s.hasMp,?_⟩
  intro h
  rcases s.hasDecide p with a|a
  · exact s.hasMp (s.hasProof ((under T []).k1 q p)) (h a)
  · exact s.hasMp (s.hasProof ((under T []).ex_falso p q)) a

theorem hasAnd (p q:Form):s.Has (.and p q)↔s.Has p∧s.Has q:=by
  exact ⟨fun h=>⟨s.hasMp (s.hasProof ((under T []).and_left p q)) h,
    s.hasMp (s.hasProof ((under T []).and_right p q)) h⟩,fun ⟨a,b⟩=>by
      unfold Form.and
      apply (s.hasNeg _).mpr
      intro c
      exact s.hasClash b (s.hasMp c a)⟩

theorem hasAllElim {x:Nat}{p:Form}(h:s.Has (.all0 x p))(t:Term)(safe:SafeSubst0 x t p):
    s.Has (p.subst0 x t):=by
  obtain ⟨n,a⟩:=h
  exact ⟨n,all0Elim a t safe⟩
theorem absentAll {x:Nat}{p:Form}(h:¬s.Has (.all0 x p)):
    ∃ y,x≠y ∧ y∉p.freeNumVars ∧ y∉boundNums p ∧ ¬s.Has (p.subst0 x (.var y)):=by
  classical
  let q:=Form.all0 x p
  let n:=pair (formHeight q) (formCode q)
  have e:schedule n=q:=scheduleSurj q
  let Γ:=s.stage n
  have neg:¬Cons T (Γ++[q]):=by
    intro con;apply h
    refine s.hasHyp (n:=n+1) ?_
    simp [stage,e,extend,Γ,con,q]
  let Δ:=Γ++[.neg q]
  let y:=witnessName Δ x p
  have wf:=witnessFacts Δ x p
  refine ⟨y,wf.1,wf.2.1,wf.2.2.1,?_⟩
  apply (s.hasNeg _).mp
  apply s.hasHyp (n:=n+1)
  simp [stage,e,extend,Γ,neg,q,Δ,y]

theorem hasWitness {x:Nat}{p:Form}(h:s.Has (.ex0 x p)):
    ∃ y,x≠y ∧ y∉p.freeNumVars ∧ y∉boundNums p ∧ s.Has (p.subst0 x (.var y)):=by
  have e:¬s.Has (.all0 x (.neg p)):=(s.hasNeg _).mp h
  obtain ⟨y,xy,hy,hb,ne⟩:=s.absentAll e
  refine ⟨y,xy,hy,hb,?_⟩
  exact (s.hasDecide _).resolve_right ne

noncomputable def diagram : LogicalDiagram T where
  Has:=s.Has
  proof:=s.hasProof
  mp:=s.hasMp
  neg:=s.hasNeg
  witness:=s.hasWitness

#print axioms diagram
#print axioms stageCons
#print axioms hasNeg
#print axioms absentAll
end Seed
end L2Logic.ACA0.ArithmeticHenkin
