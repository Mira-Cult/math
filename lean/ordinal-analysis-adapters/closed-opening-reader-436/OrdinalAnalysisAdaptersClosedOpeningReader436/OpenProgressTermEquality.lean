import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTruthLaws
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
open Classical

def equal (t u : NTerm) : Prop := s.Has (.arith eq [t,u] true)

include hEq

theorem equalRefl (t : NTerm) : s.equal eq t t :=
  s.hasProof (UniformInitial.ofParametric s.valuation
    (.arithmetic eq [t,t] true (fun v _env=>(hEq v _ _).mpr rfl)))

theorem hasTransport (A : Formula) (t u : NTerm)
    (e : s.equal eq t u) (h : s.Has (A.at t)) : s.Has (A.at u) := by
  by_contra n
  apply s.hasNegatedSequent _
    (UniformInitial.ofParametric s.valuation (ParametricProof.equalityTransport eq hEq A t u))
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with he|he|he
  · subst p;simpa [Formula.neg_neg] using h
  · subst p;exact (s.hasNeg _).mpr n
  · subst p;exact e

omit hEq in
theorem termAtShift (t u : NTerm) : (t.rename Nat.succ).subst (argSub u)=t := by
  cases t <;> rfl

theorem equalSymm {t u : NTerm} (e : s.equal eq t u) : s.equal eq u t := by
  let A := Formula.arith eq [.var 0,t.rename Nat.succ] true
  have ht : A.at t = .arith eq [t,t] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  have hu : A.at u = .arith eq [u,t] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  unfold equal
  rw [←hu]
  apply s.hasTransport eq hEq A t u e
  rw [ht]
  exact s.equalRefl eq hEq t

theorem equalTrans {t u w : NTerm} (e : s.equal eq t u) (f : s.equal eq u w) :
    s.equal eq t w := by
  let A := Formula.arith eq [.var 0,w.rename Nat.succ] true
  have hu : A.at u=.arith eq [u,w] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  have ht : A.at t=.arith eq [t,w] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  unfold equal
  rw [←ht]
  apply s.hasTransport eq hEq A u t (s.equalSymm eq hEq e)
  rw [hu]
  exact f

theorem equalSucc {t u : NTerm} (e : s.equal eq t u) :
    s.equal eq t.succ u.succ := by
  let A := Formula.arith eq [.shifted 0 0,t.succ.rename Nat.succ] true
  have ht : A.at t=.arith eq [t.succ,t.succ] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  have hu : A.at u=.arith eq [u.succ,t.succ] true := by
    simp only [A,Formula.at,Formula.subst,List.map_cons,List.map_nil,termAtShift]
    rfl
  apply s.equalSymm eq hEq
  unfold equal
  rw [←hu]
  apply s.hasTransport eq hEq A t u e
  rw [ht]
  exact s.equalRefl eq hEq t.succ

/-- Uniform finite equality transport under arbitrary numerical
substitutions in the actual ordinary formula syntax. -/
theorem hasSubstTransport (A : Formula) (f g : Nat→NTerm)
    (he : ∀ n∈A.free,s.equal eq (f n) (g n))
    (hf : s.Has (A.subst f)) : s.Has (A.subst g) := by
  let Γ := A.free.map (fun n=>Formula.arith eq [f n,g n] false)
  let f' := fun n=>if n∈A.free then f n else g n
  have hfg : A.subst f'=A.subst f := by
    apply Formula.subst_congr
    intro n hn
    simp [f',hn]
  have hΓ : ∀ p∈Γ,p.arithmeticLiteral := by
    intro p hp
    obtain ⟨n,hn,rfl⟩:=List.mem_map.mp hp
    trivial
  have hUnder (v : V) : EqualUnder (truth v) Γ f' g := by
    intro env h n
    by_cases hn : n∈A.free
    · have x := h _ (List.mem_map.mpr ⟨n,hn,rfl⟩)
      change truth v eq [(f n).eval env,(g n).eval env]≠false at x
      have y : truth v eq [(f n).eval env,(g n).eval env]=true := by
        cases e:truth v eq [(f n).eval env,(g n).eval env] <;> simp_all
      simpa [f',hn] using (hEq v _ _).mp y
    · simp [f',hn]
  let d := UniformInitial.ofParametric s.valuation
    (ParametricProof.transport (B:=B) (truth:=truth) A Γ hΓ f' g hUnder)
  by_contra e
  apply s.hasNegatedSequent _ d
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with he'|he'|hp
  · subst p;simpa [Formula.neg_neg,hfg] using hf
  · subst p;exact (s.hasNeg _).mpr e
  · obtain ⟨n,hn,rfl⟩:=List.mem_map.mp hp
    exact he n hn

theorem hasSubstCongr (A : Formula) (f g : Nat→NTerm)
    (he : ∀ n∈A.free,s.equal eq (f n) (g n)) :
    s.Has (A.subst f)↔s.Has (A.subst g) :=
  ⟨s.hasSubstTransport eq hEq A f g he,
   s.hasSubstTransport eq hEq A g f (fun n hn=>s.equalSymm eq hEq (he n hn))⟩

def termSetoid : Setoid NTerm where
  r := s.equal eq
  iseqv := ⟨s.equalRefl eq hEq,fun h=>s.equalSymm eq hEq h,
    fun h k=>s.equalTrans eq hEq h k⟩

#print axioms hasSubstCongr
#print axioms termSetoid
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
