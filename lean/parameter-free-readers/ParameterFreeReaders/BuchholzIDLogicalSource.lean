import ParameterFreeReaders.BuchholzIDFreeVars
import ParameterFreeReaders.BuchholzIDInitialCompiler

namespace ParameterFreeReaders.Buchholz.ID

/-- Closed numerical axioms have either an actual complementary
literal pair or a true arithmetic literal at each valuation. -/
def ClosedAxValid (truth : Nat → List Nat → Bool) (Γ : Sequent) : Prop :=
  (∃ A∈Γ,A.neg∈Γ ∧ A.rank=0) ∨
    ∀ env, ∃ s args pos, Formula.arith s args pos∈Γ ∧ truth s (args.map (NTerm.eval env))=pos

def groundSub (env : Nat → Nat) : Nat → NTerm := fun n=>.num (env n)

/-- Open numerical axioms may have an arithmetic-literal witness or
a syntactically complementary literal pair after any numerical
instantiation. This implements atomic equality transport without
adding a new runtime proof constructor. -/
def OpenAxValid (truth : Nat → List Nat → Bool) (Γ : Sequent) : Prop :=
  ∀ env,
    (∃ A∈Γ.map (Formula.subst (groundSub env)),
      A.neg∈Γ.map (Formula.subst (groundSub env)) ∧ A.rank=0) ∨
    ∃ s args pos, Formula.arith s args pos∈Γ ∧ truth s (args.map (NTerm.eval env))=pos

theorem NTerm.groundSubEval (t : NTerm) (env : Nat → Nat) :
    t.subst (groundSub env)=.num (t.eval env) := by cases t <;> rfl

theorem Formula.groundAfter (p : Formula) (f : Nat → NTerm) (env : Nat → Nat) :
    (p.subst f).subst (groundSub env)=p.subst (groundSub (fun n=>(f n).eval env)) := by
  rw [Formula.subst_comp]
  congr 1
  funext n
  exact NTerm.groundSubEval _ _

theorem ClosedAxValid.toOpen {truth : Nat → List Nat → Bool} {Γ : Sequent}
    (h : ClosedAxValid truth Γ) : OpenAxValid truth Γ := by
  intro env
  rcases h with ⟨A,ha,hn,hr⟩|h
  · apply Or.inl
    refine ⟨A.subst (groundSub env),List.mem_map.mpr ⟨A,ha,rfl⟩,?_,by simpa [Formula.rank_subst] using hr⟩
    rw [←Formula.neg_subst]
    exact List.mem_map.mpr ⟨A.neg,hn,rfl⟩
  · exact Or.inr (h env)

theorem OpenAxValid.closed {truth : Nat → List Nat → Bool} {Γ : Sequent}
    (h : OpenAxValid truth Γ) (hc : ∀ p∈Γ,p.free=[]) : ClosedAxValid truth Γ := by
  have he : Γ.map (Formula.subst (groundSub (fun _=>0)))=Γ := by
    calc
      Γ.map (Formula.subst (groundSub (fun _=>0)))=Γ.map id := by
        apply List.map_congr_left
        intro p hp
        exact p.closed_subst _ (hc p hp)
      _=Γ := List.map_id _
  have h' := h (fun _=>0)
  rw [he] at h'
  rcases h' with h'|⟨s,args,pos,hm,ht⟩
  · exact Or.inl h'
  · apply Or.inr
    intro env
    refine ⟨s,args,pos,hm,?_⟩
    have ha : args.map (NTerm.eval env)=args.map (NTerm.eval (fun _=>0)) := by
      apply List.map_congr_left
      intro t hj
      have hfree := hc _ hm
      have htf : t.free=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv
        have hv' : v∈(Formula.arith s args pos).free := List.mem_flatMap.mpr ⟨t,hj,hv⟩
        rw [hfree] at hv'
        cases hv'
      cases t <;> simp_all [NTerm.free,NTerm.eval]
    rwa [ha]

theorem OpenAxValid.subst {truth : Nat → List Nat → Bool} {Γ : Sequent}
    (h : OpenAxValid truth Γ) (f : Nat → NTerm) :
    OpenAxValid truth (Γ.map (Formula.subst f)) := by
  intro env
  have ht := h (fun n=>(f n).eval env)
  rcases ht with hp|⟨s,args,pos,hm,ht⟩
  · apply Or.inl
    have he : (Γ.map (Formula.subst f)).map (Formula.subst (groundSub env))=
        Γ.map (Formula.subst (groundSub (fun n=>(f n).eval env))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact a.groundAfter f env
    rw [he]
    exact hp
  · exact Or.inr ⟨s,args.map (NTerm.subst f),pos,List.mem_map.mpr ⟨_,hm,rfl⟩,
      by simpa [List.map_map,Function.comp_def,NTerm.eval_subst] using ht⟩

/-- Valid source proofs of the one-sided calculus. Eigenvariables are
introduced only in finite initial derivations; their instantiations are
performed before the normalization constructors operate. -/
def LogicalValid (B : Bank) (truth : Nat → List Nat → Bool) : Proof → Prop
  | .ax Γ => OpenAxValid truth Γ
  | .conj _ _ x y => LogicalValid B truth x ∧ LogicalValid B truth y
  | .R C x y => (C.complexCut ∨ C.arithmeticLiteral) ∧ LogicalValid B truth x ∧ LogicalValid B truth y
  | .disj _ _ _ h | .E h | .ex _ _ h => LogicalValid B truth h
  | .all A h => h.initial ∧ LogicalValid B truth h ∧ 0 ∉ ((h.sequent B).remove [A]).free
  | .closure i _ h => i<B.operators.length ∧ LogicalValid B truth h
  | .ind _ _ => True
  | .least i _ _ => i<B.operators.length
  | .J C n h =>
    C.isConjunctive ∧ (match C with | .conj .. => n<2 | _ => True) ∧ LogicalValid B truth h
  | .S i _ Pi h =>
    Pi.positive i ∧
      (∃ q,h=.D i q ∧ q.degree=0 ∧ (q.sequent B).positive i ∧ q.closed) ∧
      LogicalValid B truth h
  | .D σ h => h.degree=0 ∧ (h.sequent B).positive σ ∧ LogicalValid B truth h

theorem Sequent.map_sub (Γ Δ : Sequent) (f : Formula → Formula) (h : Γ.Sub Δ) :
    Sequent.Sub (Γ.map f) (Δ.map f) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨r,h r hr,rfl⟩

theorem Sequent.remove_map_sub {Γ Γ' Δ : Sequent} (f : Formula → Formula)
    (hh : Γ'.Sub (Γ.map f)) :
    (Γ'.remove (Δ.map f)).Sub ((Γ.remove Δ).map f) := by
  intro p hp
  obtain ⟨hm,hn⟩ := mem_remove.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (hh p hm)
  apply List.mem_map.mpr
  refine ⟨r,mem_remove.mpr ⟨hr,?_⟩,rfl⟩
  intro h
  exact hn (List.mem_map.mpr ⟨r,h,rfl⟩)

theorem Sequent.sub_cons {Γ Δ : Sequent} (a : Formula) (hh : Γ.Sub Δ) :
    Sequent.Sub (a::Γ) (a::Δ) := by
  intro p hp
  rcases List.mem_cons.mp hp with h|h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons.mpr (Or.inr (hh p h))

theorem Sequent.sub_append_pair {Γ Γ' Δ Δ' : Sequent} (h : Γ.Sub Δ) (g : Γ'.Sub Δ') :
    (Γ++Γ').Sub (Δ++Δ') := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact List.mem_append.mpr (Or.inl (h p hp))
  · exact List.mem_append.mpr (Or.inr (g p hp))

theorem Proof.initialLogicalSubst (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (h : Proof) (hi : h.initial) (hv : LogicalValid B truth h) (f : Nat → NTerm) :
    LogicalValid B truth (h.subst f) ∧
      ((h.subst f).sequent B).Sub ((h.sequent B).map (Formula.subst f)) := by
  induction h generalizing f with
  | ax Γ => exact ⟨OpenAxValid.subst hv f,fun _ h=>h⟩
  | conj A C x y ix iy =>
    obtain ⟨vx,sx⟩ := ix hi.1 hv.1 f
    obtain ⟨vy,sy⟩ := iy hi.2 hv.2 f
    refine ⟨⟨vx,vy⟩,?_⟩
    simpa only [Proof.subst,Proof.sequent,List.map_cons,List.map_nil,List.map_append,Formula.subst] using
      Sequent.sub_cons (Formula.conj (A.subst f) (C.subst f))
        (Sequent.sub_append_pair (Sequent.remove_map_sub (Formula.subst f) (Δ:=[A]) sx)
          (Sequent.remove_map_sub (Formula.subst f) (Δ:=[C]) sy))
  | disj A C r h ih =>
    obtain ⟨v,s⟩ := ih hi hv f
    refine ⟨v,?_⟩
    have hr := Sequent.remove_map_sub (Formula.subst f) (Δ:=[if r then C else A]) s
    cases r <;> simpa [Proof.subst,Proof.sequent,Formula.subst] using
      Sequent.sub_cons (Formula.disj (A.subst f) (C.subst f)) hr
  | all A h ih =>
    obtain ⟨v,s⟩ := ih hi hv.2.1 (subLift f)
    have r := Sequent.remove_map_sub (Formula.subst (subLift f)) (Δ:=[A]) s
    have fresh : 0∉((h.subst (subLift f)).sequent B |>.remove [A.subst (subLift f)]).free := by
      intro hz
      obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (r p hp)
      exact q.noFreeZero_lift f (fun hm=>hv.2.2 (List.mem_flatMap.mpr ⟨q,hq,hm⟩)) hz
    refine ⟨⟨h.initialSubst _ hi,v,fresh⟩,?_⟩
    apply Sequent.sub_cons
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (r q hq)
    rw [a.dropSubst f (fun hm=>hv.2.2 (List.mem_flatMap.mpr ⟨a,ha,hm⟩))]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
  | ex A t h ih =>
    obtain ⟨v,s⟩ := ih hi hv f
    refine ⟨v,?_⟩
    simpa only [Proof.subst,Proof.sequent,List.map_cons,List.map_nil,Formula.subst,Formula.at_subst] using
      Sequent.sub_cons (Formula.ex (A.subst (subLift f)))
        (Sequent.remove_map_sub (Formula.subst f) (Δ:=[A.at t]) s)
  | closure i t h ih =>
    obtain ⟨v,s⟩ := ih hi hv.2 f
    refine ⟨⟨hv.1,v⟩,?_⟩
    simpa only [Proof.subst,Proof.sequent,List.map_cons,List.map_nil,Formula.subst,Bank.operatorAtSubst B hB] using
      Sequent.sub_cons (Formula.row i (t.subst f) true)
        (Sequent.remove_map_sub (Formula.subst f) (Δ:=[(B.operator i).at t]) s)
  | ind F t =>
    refine ⟨trivial,?_⟩
    simp only [Proof.subst,Proof.sequent,List.map_cons,List.map_nil,Formula.neg_subst,
      Formula.at_subst,Formula.inductionFailureSubst,NTerm.subst]
    exact fun _ h=>h
  | least i F t =>
    refine ⟨hv,?_⟩
    simp only [Proof.subst,Proof.sequent,List.map_cons,List.map_nil,Formula.subst,
      Bank.closureFailureSubst B hB,Formula.at_subst]
    exact fun _ h=>h
  | R C x y ix iy =>
    obtain ⟨vx,sx⟩ := ix hi.1 hv.2.1 f
    obtain ⟨vy,sy⟩ := iy hi.2 hv.2.2 f
    refine ⟨⟨?_,vx,vy⟩,?_⟩
    · have hc := hv.1
      cases C with
      | row i t pos => cases pos <;> simp_all [Formula.complexCut,Formula.arithmeticLiteral,Formula.subst]
      | _ => simp_all [Formula.complexCut,Formula.arithmeticLiteral,Formula.subst]
    · simpa only [Proof.subst,Proof.sequent,List.map_append,List.map_cons,List.map_nil,Formula.neg_subst] using
        Sequent.sub_append_pair (Sequent.remove_map_sub (Formula.subst f) (Δ:=[C]) sx)
          (Sequent.remove_map_sub (Formula.subst f) (Δ:=[C.neg]) sy)
  | J C n h ih | S i F Pi h ih | E h ih | D i h ih => cases hi

theorem Proof.identityInitial (p : Formula) : (Proof.identity p).initial := by
  induction p <;> simp [Proof.identity,Proof.initial, *]

theorem Proof.identityLogical (B : Bank) (truth : Nat → List Nat → Bool) (p : Formula) :
    LogicalValid B truth (Proof.identity p) := by
  induction p with
  | arith sym args pos =>
    apply ClosedAxValid.toOpen
    apply Or.inl
    exact ⟨.arith sym args pos,by simp,by simp [Formula.neg],rfl⟩
  | row i t pos =>
    apply ClosedAxValid.toOpen
    apply Or.inl
    exact ⟨.row i t pos,by simp,by simp [Formula.neg],rfl⟩
  | conj A C ia ic | disj A C ia ic => exact ⟨ia,ic⟩
  | all A ia =>
    refine ⟨identityInitial A,ia,?_⟩
    intro hz
    obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hp,hn⟩ := Sequent.mem_remove.mp hp
    change p∈Formula.ex A.neg.shiftParams :: ((identity A).sequent B).remove [A.neg.shiftParams.at (.var 0)] at hp
    rw [Formula.shiftParams_at_var] at hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact A.neg.shiftedBinderFresh hz
    · obtain ⟨hp,hn'⟩ := Sequent.mem_remove.mp hp
      have hs := identitySequent B A p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
      rcases hs with rfl|rfl <;> simp_all
  | ex A ia =>
    refine ⟨identityInitial A,ia,?_⟩
    intro hz
    obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hp,hn⟩ := Sequent.mem_remove.mp hp
    change p∈Formula.ex A.shiftParams :: ((identity A).sequent B).remove [A.shiftParams.at (.var 0)] at hp
    rw [Formula.shiftParams_at_var] at hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact A.shiftedBinderFresh hz
    · obtain ⟨hp,hn'⟩ := Sequent.mem_remove.mp hp
      have hs := identitySequent B A p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
      rcases hs with rfl|rfl <;> simp_all

theorem Proof.inductionLogical (B : Bank) (truth : Nat → List Nat → Bool)
    (F : Formula) (n : Nat) : LogicalValid B truth (Proof.inductionProof F n) := by
  induction n with
  | zero => exact identityLogical B truth _
  | succ n ih => exact ⟨ih,identityLogical B truth _⟩

#print axioms Proof.identityLogical
#print axioms Proof.inductionLogical

#print axioms Proof.initialLogicalSubst

end ParameterFreeReaders.Buchholz.ID
