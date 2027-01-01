import OrdinalAnalysisAdaptersGroundReader436.RestrictedArithmetic
import L2Logic.CodedGraphs
/-! Order and polynomial pairing arithmetic in the literal restricted
RCA₀ calculus. All induction predicates in this file are quantifier-free. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Context
open L2Logic.L2 LogicCommon.Hilbert PALogic.PAControls
open PALogic.Spec.PA (Term)
variable {Γ : List Form}

theorem byOr {p q r : Form}(h:D Γ (.or p q))(a:D (Γ++[p]) r)(b:D (Γ++[q]) r):D Γ r :=
  mp ((under Γ).or_elim (introImp a) (introImp b)) h

theorem absurdTo {p q : Form}(h:D Γ (.neg p))(d:D Γ p):D Γ q :=
  mp (mp ((under Γ).ex_falso _ _) h) d

theorem qfInductionAt (P : Term→Form)(x:Nat)(u:Term)
    (guard:SigmaOne (P (.var x)))(safe:∀ w,SafeSubst0 x w (P (.var x)))
    (sub:∀ w,(P (.var x)).subst0 x w=P w)
    (base:D [] (P .zero))
    (step:D [P (.var x)] (P (.succ (.var x)))):Derives false (P u):=by
  have d:D [] (.all0 x (P (.var x))):=
    ind guard (safe _) (safe _) (by rwa [sub]) (by rwa [sub]) (by simp)
  have f:=all0Elim d u (safe u)
  rw [sub] at f
  exact f

theorem notLtSelf (a:Term):D Γ (.neg (.lt a a)):=by
  have h:D Γ (.neg (.lt (.add .zero a) a)):=lift (ltAddImpossible .zero a)
  exact mp ((under Γ).contrapos (ltRwLeft a (eqSymm (lift (zero_add a))))) h

theorem zeroLtSucc (a:Term):D Γ (.lt .zero (.succ a)):=
  mp (ltRwRight .zero (congrSucc (lift (zero_add a)))) (lift (ltAddSucc .zero a))

def trichotomy (a b:Term):Form:=.or (.lt a b) (.or (.eq a b) (.lt b a))
private theorem trichotomyZero (a:Term):D [] (trichotomy a .zero):=by
  let z:=freshVar a.vars
  have hz:z∉a.vars:=freshVar_not_mem _
  let A:=Form.eq a .zero
  let E:=Form.eq a (.succ (.var z))
  let B:=Form.ex0 z E
  apply byOr (p:=A) (q:=B) (lift (natCases a z hz))
  · exact (under _).or_inr ((under _).or_inl (hyp (by simp [A])))
  · apply ex0Elim (p:=E) (x:=z) (hyp (by simp [B]))
    · have eq:D [B,E] E:=hyp (by simp)
      exact (under _).or_inr ((under _).or_inr (mp (ltRwRight .zero (eqSymm eq)) (zeroLtSucc _)))
    · intro p hp
      obtain rfl:=List.mem_singleton.mp hp
      simp [B,Form.ex0,Form.freeNumVars]
    · simp [trichotomy,Form.or,Form.freeNumVars,Term.vars,hz]

private theorem trichotomyNext (a b:Term):D [trichotomy a b] (trichotomy a (.succ b)):=by
  let Γ:List Form:=[trichotomy a b]
  have old:D Γ (trichotomy a b):=hyp (by simp [Γ])
  apply byOr old
  · exact (under _).or_inl (ltSuccRight (hyp (by simp)))
  · apply byOr (hyp (p:=.or (.eq a b) (.lt b a)) (by simp))
    · exact (under _).or_inl (ltSuccFromEq (hyp (by simp)))
    · let Δ:=Γ++[Form.or (.eq a b) (.lt b a),Form.lt b a]
      have ba:D Δ (.lt b a):=hyp (by simp [Δ])
      let z:=freshVar (a.vars++b.vars)
      have hz:z∉a.vars∧z∉b.vars:=by simpa [z] using freshVar_not_mem (a.vars++b.vars)
      let E:=Form.eq a (.succ (.var z))
      let B:=Form.ex0 z E
      apply byOr (p:=.eq a .zero) (q:=B) (lift (natCases a z hz.1))
      · have az:D (Δ++[Form.eq a .zero]) (.eq a .zero):=hyp (by simp)
        have l:=mp (ltRwRight b az) (more _ ba)
        exact absurdTo (lift (.ax (.ltZero b) trivial trivial)) l
      · apply ex0Elim (p:=E) (x:=z) (hyp (by simp [B]))
        · let Θ:=Δ++[B,E]
          have eq:D Θ E:=hyp (by simp [Θ])
          have l:D Θ (.lt b (.succ (.var z))) :=
            mp (ltRwRight b eq) (more _ (more _ ba))
          have cases:=mp ((under Θ).iff_mp (lift (.ax (.ltSucc b (.var z)) trivial trivial))) l
          apply byOr cases
          · have bz:D (Θ++[Form.lt b (.var z)]) (.lt b (.var z)):=hyp (by simp)
            have q:=ltSuccCongr bz
            exact (under _).or_inr ((under _).or_inr (mp (ltRwRight (.succ b) (eqSymm (more _ eq))) q))
          · have bz:D (Θ++[Form.eq b (.var z)]) (.eq b (.var z)):=hyp (by simp)
            have q:=congrSucc bz
            exact (under _).or_inr ((under _).or_inl (eqTrans (more _ eq) (eqSymm q)))
        · intro p hp
          simp [Δ,Γ] at hp
          rcases hp with rfl|rfl|rfl|rfl <;>
            simp [trichotomy,B,Form.or,Form.ex0,Form.freeNumVars,Term.vars,hz.1,hz.2]
        · simp [trichotomy,Form.or,Form.freeNumVars,Term.vars,hz.1,hz.2]

theorem ltTrichotomy (a b:Term):Derives false (trichotomy a b):=by
  let x:=freshVar a.vars
  have hx:x∉a.vars:=freshVar_not_mem _
  apply qfInductionAt (trichotomy a) x b
  · trivial
  · intro w; trivial
  · intro w
    simp [trichotomy,Form.or,Form.subst0,Term.subst,term_subst_of_not_mem a x w hx]
  · exact trichotomyZero a
  · exact trichotomyNext a _

end L2Logic.RCA0.Context
