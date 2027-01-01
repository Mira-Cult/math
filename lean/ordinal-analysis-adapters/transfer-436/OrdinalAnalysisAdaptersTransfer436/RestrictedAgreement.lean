import OrdinalAnalysisAdaptersTransfer436.TupleMinimum
import L2Logic.PRRecAgreement

/-!
# Admissible trace agreement induction in the restricted calculus

Search terms · RCA₀ | prenex Σ₁ | bounded remainders | PR graph
functionality | nonstandard agreement | two β traces

The public invariant of PRRecAgreement compares values at a common
index. Its direct use as an induction axiom fails the RCA₀ syntactic
check. Bound each value by its modulus and express each bounded quotient
by a negated guarded universal. An equivalence in RCA₀ then permits
induction with the original hypotheses and conclusion.
-/
set_option autoImplicit false
namespace L2Logic.RCA0.Agreement
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (betaL2 betaProduct AgreementData)
open PALogic.Spec.PA (Term)

variable {Γ : List Form}
abbrev v := Term.var

/-- The result applies to every pair of traces, even the trivial ones. -/
theorem rejected (A : AgreementData) (i : Term) : sigmaCheck (A.invariant i) = false := rfl

private theorem allMap {p q : Form} (x : Nat) (d : D [] (.imp p q)) :
    D [] (.imp (.all0 x p) (.all0 x q)) :=
  Derives.mp (.ax (.all0Dist x p q) trivial trivial) (.gen0 x d)

/-- The literal β representation uses the left side. The bounded guard
only recognizes the right side. -/
private theorem shift (x : Nat) (a b : Form) :
    D [] (.iff (.ex0 x (.and a b)) (.neg (.all0 x (.imp a (.neg b))))) :=
  iffIntro ((under []).contrapos (allMap x (hilbert.dni (.imp a (.neg b)))))
    ((under []).contrapos (allMap x (hilbert.dne (.imp a (.neg b)))))

def modulus (c i : Term) := Term.add (.num 1) (betaProduct c i)
def quotient (b c i u : Term) :=
  Form.neg (.all0 11 (.imp (.lt (v 11) (.succ b))
    (.neg (.eq b (.add (.mul (v 11) (modulus c i)) u)))))

private theorem split {b c i u : Term} (d : D Γ (betaL2 b c i u)) :
    D Γ (.lt u (modulus c i)) ∧ D Γ (quotient b c i u) :=
  ⟨left d,mp ((under Γ).iff_mp (lift (shift 11 (.lt (v 11) (.succ b))
    (.eq b (.add (.mul (v 11) (modulus c i)) u))))) (right d)⟩

private theorem join {b c i u : Term} (h : D Γ (.lt u (modulus c i)))
    (d : D Γ (quotient b c i u)) : D Γ (betaL2 b c i u) :=
  pair h (mp ((under Γ).iff_mpr (lift (shift 11 (.lt (v 11) (.succ b))
    (.eq b (.add (.mul (v 11) (modulus c i)) u))))) d)

def inner (A : AgreementData) (i : Term) :=
  Form.imp (quotient A.b A.c i (v A.r))
    (.imp (quotient A.b' A.c' i (v A.s)) (.eq (v A.r) (v A.s)))

def boundedClause (A : AgreementData) (i : Term) :=
  Form.all0 A.r (.imp (.lt (v A.r) (modulus A.c i))
    (.all0 A.s (.imp (.lt (v A.s) (modulus A.c' i)) (inner A i))))

def boundedInvariant (A : AgreementData) (i : Term) :=
  Form.imp (.lt i (.succ A.k)) (boundedClause A i)

theorem bounded (A : AgreementData) (i : Term) (h : A.Ready)
    (ri : A.r ∉ i.vars) (si : A.s ∉ i.vars)
    (b : 11 ∉ A.b.vars) (b' : 11 ∉ A.b'.vars) :
    Bounded (boundedInvariant A i) := by
  have rc := (AgreementData.paramFresh h.2.2.2.1).2.1
  have sc := (AgreementData.paramFresh h.2.2.2.2).2.2.2.1
  simp [boundedInvariant,boundedClause,inner,quotient,Bounded,modulus,
    betaProduct, Term.num, Term.vars, v,rc,sc,ri,si,b,b']

private theorem assumeF {p q : Form} (proof : D (Γ++[p]) p → D (Γ++[p]) q) :
    D Γ (.imp p q) := introImp (proof (hyp (by simp)))

private theorem forward (A : AgreementData) (i : Term) (h : A.Ready)
    (si : A.s∉i.vars) : D [] (.imp (A.clause i) (boundedClause A i)) := by
  apply assumeF
  intro d
  apply gen0 _ (by
    intro p e
    obtain rfl := List.mem_singleton.mp e
    simp [AgreementData.clause,Form.freeNumVars])
  apply assumeF
  intro lb
  apply gen0 _ (by
    intro p e
    simp at e
    rcases e with rfl|rfl
    · simp [AgreementData.clause,Form.freeNumVars]
    · simp [Form.freeNumVars,Term.vars,modulus,betaProduct,Term.num,si,
        (AgreementData.paramFresh h.2.2.2.2).2.1,Ne.symm h.1])
  apply assumeF
  intro rb
  apply assumeF
  intro lq
  apply assumeF
  intro rq
  have a := join (more _ (more _ (more _ lb))) (more (quotient A.b' A.c' i (v A.s)) lq)
  have b := join (more _ (more _ rb)) rq
  exact mp (mp (more _ (more _ (more _ (more _ (all0Self (all0Self d)))))) a) b

private theorem backward (A : AgreementData) (i : Term) (h : A.Ready)
    (si : A.s∉i.vars) : D [] (.imp (boundedClause A i) (A.clause i)) := by
  apply assumeF
  intro d
  apply gen0 _ (by
    intro p e
    obtain rfl := List.mem_singleton.mp e
    simp [boundedClause,Form.freeNumVars])
  apply gen0 _ (by
    intro p e
    obtain rfl := List.mem_singleton.mp e
    simp [boundedClause,Form.freeNumVars,v,Term.vars,modulus,betaProduct,Term.num,si,
      (AgreementData.paramFresh h.2.2.2.2).2.1,Ne.symm h.1])
  apply assumeF
  intro a
  apply assumeF
  intro b
  obtain ⟨la,qa⟩ := split (more (betaL2 A.b' A.c' i (v A.s)) a)
  obtain ⟨lb,qb⟩ := split b
  have first := mp (more _ (more _ (all0Self d))) la
  exact mp (mp (mp (all0Self first) lb) qa) qb

private theorem before {a b : Form} (u : Form) (d : D [] (.imp a b)) :
    D [] (.imp (.imp u a) (.imp u b)) := by
  apply assumeF
  intro hy
  apply assumeF
  intro hx
  exact mp (lift d) (mp (more _ hy) hx)

theorem equiv (A : AgreementData) (i : Term) (h : A.Ready)
    (si : A.s∉i.vars) : Derives false (.iff (A.invariant i) (boundedInvariant A i)) :=
  iffIntro (Γ:=[]) (before (.lt i (.succ A.k)) (forward A i h si))
    (before _ (backward A i h si))

/-- The exact induction axiom remains a theorem whenever there is a proved
equivalence to a predicate recognized by the guard. -/
theorem derivedInduction {p q : Form} (x : Nat) (guard : SigmaOne q)
    (e : Derives false (.iff p q)) : Derives false (inductionAx x p) := by
  change D [] _
  apply assumeF
  intro base
  apply assumeF
  intro step
  apply Least.indEquivalent guard e (more _ base)
  · exact mp (more _ (all0Self step)) (hyp (by simp))
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · intro use
      rcases ACA0.Context.formSubstFree use with ⟨_,ne⟩|nz
      · exact ne rfl
      · contradiction
    · simp [Form.freeNumVars]

theorem derived (A : AgreementData) (x : Nat) (h : A.Ready)
    (rx : A.r≠x) (sx : A.s≠x)
    (b : 11 ∉ A.b.vars) (b' : 11 ∉ A.b'.vars) :
    Derives false (inductionAx x (A.invariant (v x))) := by
  have si : A.s∉(v x).vars := by simp [Term.vars,sx]
  have bd := bounded A (v x) h (by simp [Term.vars,rx]) si b b'
  exact derivedInduction (q:=boundedInvariant A (v x)) x bd (equiv A (v x) h si)

/-- Reject the original induction leaf, accept a tree with exactly its
conclusion. Both guards validate the same replacement. -/
theorem replacement (A : AgreementData) (x : Nat) (h : A.Ready)
    (rx : A.r≠x) (sx : A.s≠x)
    (b : 11 ∉ A.b.vars) (b' : 11 ∉ A.b'.vars) :
    let a := ACA0.AxCertificate.ind x (A.invariant (v x))
    (∀ wkl, check wkl (.ax a) a.conclusion = false) ∧
    ∃ c, ∀ wkl, check wkl c a.conclusion = true := by
  exact ⟨fun _ => rfl,Least.sharedCertificate (derived A x h rx sx b b')⟩


open L2Logic.ACA0 (Certificate AxCertificate)

/-- The proof table is finite input data. A malformed or unrelated entry
is skipped. If nothing checks, the rejected leaf remains rejected. -/
private def find (a : AxCertificate) : List Certificate → Certificate
  | [] => .ax a
  | c::cs => if check false c a.conclusion then c else find a cs

private theorem findLaw (a : AxCertificate) (v : a.Valid) (cs : List Certificate) :
    (find a cs).Accepts (Extra false) a.conclusion ∧
    (Restricted (find a cs) ↔ Allowed a ∨ ∃ d ∈ cs, check false d a.conclusion = true) := by
  induction cs with
  | nil => exact ⟨⟨v,rfl⟩,by simp [find,Restricted]⟩
  | cons c cs ih =>
    rw [find]
    split
    next ok =>
      obtain ⟨u,e⟩ := (checkExact _ _ _).mp ok
      exact ⟨e,fun _ => .inr ⟨c,List.mem_cons_self,ok⟩,fun _ => u⟩
    next no =>
      refine ⟨ih.1,?_⟩
      simp [ih.2,no]

def leaves : Certificate → List AxCertificate
  | .ax a => [a]
  | .extra _ => []
  | .gen0 _ _ c | .gen1 _ _ c => leaves c
  | .mp _ _ c d => leaves c ++ leaves d

/-- Substitute only unapproved built-in leaves. In particular, preserve
all original modus ponens and generalization nodes and their annotations. -/
def repair (rs : List Certificate) : Certificate → Certificate
  | .ax a => if allowedCheck a then .ax a else find a rs
  | .extra f => .extra f
  | .gen0 x p c => .gen0 x p (repair rs c)
  | .gen1 x p c => .gen1 x p (repair rs c)
  | .mp p q c d => .mp p q (repair rs c) (repair rs d)

def Covered (rs : List Certificate) (a : AxCertificate) :=
  Allowed a ∨ ∃ d ∈ rs, check false d a.conclusion = true

private theorem repairLaw (rs : List Certificate) {c : Certificate} (v : c.Valid (Extra false)) :
    (repair rs c).Accepts (Extra false) c.conclusion ∧
    (Restricted (repair rs c) ↔ ∀ a∈leaves c, Covered rs a) := by
  induction c with
  | ax a =>
    rw [repair]
    split
    next ok =>
      have u := (allowedExact a).mp ok
      exact ⟨⟨v,rfl⟩,by simp [Restricted,leaves,Covered,u]⟩
    next =>
      obtain ⟨a',e⟩ := findLaw a v rs
      exact ⟨a',by simpa [leaves,Covered] using e⟩
  | extra f => exact ⟨⟨v,rfl⟩,by simp [repair,Restricted,leaves]⟩
  | gen0 x p c ih | gen1 x p c ih =>
    obtain ⟨⟨u,e⟩,h⟩ := ih v.1
    exact ⟨⟨⟨u,e.trans v.2⟩,rfl⟩,h⟩
  | mp p q c d ih jh =>
    obtain ⟨⟨⟨vc,vd⟩,ec⟩,ed⟩ := v
    obtain ⟨⟨u,e⟩,h⟩ := ih vc
    obtain ⟨⟨u',e'⟩,h'⟩ := jh vd
    exact ⟨⟨⟨⟨⟨u,u'⟩,e.trans ec⟩,e'.trans ed⟩,rfl⟩,
      by simp only [repair,Restricted,leaves,h,h',List.forall_mem_append]⟩

/-- The source uses the original built-in rules with precisely the RCA₀
extras. An invalid source has no transfer claim. -/
theorem exact (rs : List Certificate) {c : Certificate} {p : Form}
    (input : c.Accepts (Extra false) p) :
    check false (repair rs c) p = true ↔ ∀ a∈leaves c, Covered rs a := by
  obtain ⟨v,rfl⟩ := input
  obtain ⟨ok,e⟩ := repairLaw rs v
  rw [checkExact,Accepts,and_iff_left ok]
  exact e

def TraceInduction (a : AxCertificate) : Prop :=
  ∃ (A : AgreementData) (x : Nat), A.Ready ∧ A.r ≠ x ∧ A.s ≠ x ∧
    11 ∉ A.b.vars ∧ 11 ∉ A.b'.vars ∧ a = .ind x (A.invariant (v x))

private theorem cover (as : List AxCertificate)
    (h : ∀ a∈as, Allowed a ∨ TraceInduction a) :
    ∃ rs, ∀ a∈as, Covered rs a := by
  induction as with
  | nil => exact ⟨[],by simp⟩
  | cons a as ih =>
    obtain ⟨rs,e⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m))
    rcases h a List.mem_cons_self with ok | ⟨A,x,u,r,s,b,b',rfl⟩
    · exact ⟨rs,List.forall_mem_cons.mpr ⟨.inl ok,e⟩⟩
    obtain ⟨d,od⟩ := (replacement A x u r s b b').2
    refine ⟨d::rs,List.forall_mem_cons.mpr ⟨.inr ⟨d,List.mem_cons_self,od false⟩,?_⟩⟩
    intro c m
    rcases e c m with ok | ⟨t,mem,ht⟩
    · exact .inl ok
    · exact .inr ⟨t,List.mem_cons_of_mem _ mem,ht⟩

/-- Existence of a finite replacement table for any such tree.
No uniform numerical producer of these tables is assumed. -/
theorem repairTraces {c : Certificate} {p : Form} (input : c.Accepts (Extra false) p)
    (shape : ∀ a∈leaves c, Allowed a ∨ TraceInduction a) :
    ∃ rs, ∀ wkl, check wkl (repair rs c) p = true := by
  obtain ⟨rs,e⟩ := cover _ shape
  have accepted := (checkExact _ _ _).mp ((exact rs input).mpr e)
  refine ⟨rs,fun wkl => (checkExact _ _ _).mpr ?_⟩
  cases wkl
  · exact accepted
  · exact toWKL accepted

private def inductionIndex : Form → Nat
  | .imp _ (.imp _ (.all0 x _)) => x
  | _ => 0

/-- Every fixed table misses some valid one-leaf trace induction.
A procedure could still compute fresh tables from its input. -/
theorem noUniversalTable (rs : List Certificate) :
    ∃ a, TraceInduction a ∧ (Certificate.ax a).Accepts (Extra false) a.conclusion ∧
      check false (repair rs (.ax a)) a.conclusion = false := by
  let A : AgreementData := ⟨.zero,.zero,.zero,.zero,.zero,0,1⟩
  let measure := fun c : Certificate => inductionIndex c.conclusion
  let x := rs.toFinset.sup measure + 12
  let a := AxCertificate.ind x (A.invariant (v x))
  have h : (Certificate.ax a).Accepts (Extra false) a.conclusion :=
    ⟨⟨⟨A.arith _,ACA0.Context.safeNumZero _ _⟩, ACA0.Context.safeNumSuccSelf _ _⟩,rfl⟩
  have r : A.r ≠ x := by change 0 ≠ _ + 12; omega
  have s : A.s ≠ x := by change 1 ≠ _ + 12; omega
  refine ⟨a,⟨A,x,by unfold AgreementData.Ready; decide,r,s,by decide,by decide,rfl⟩,h,Bool.eq_false_iff.mpr ?_⟩
  intro ok
  rcases (exact rs h).mp ok a (by simp [leaves]) with allowed|⟨d,mem,good⟩
  · have impossible := (allowedExact a).mpr allowed
    contradiction
  · have hi := Finset.le_sup (f:=measure) (List.mem_toFinset.mpr mem)
    have eq : measure d = x := congrArg inductionIndex ((checkExact _ _ _).mp good).2.2
    rw [eq] at hi
    unfold x at hi
    omega

end L2Logic.RCA0.Agreement
