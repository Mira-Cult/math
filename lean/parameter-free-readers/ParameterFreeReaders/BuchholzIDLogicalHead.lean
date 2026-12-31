import ParameterFreeReaders.BuchholzIDLogicalScope

namespace ParameterFreeReaders.Buchholz.ID

/-- The high-input class used for logical preservation. The larger
raw witness class is used only by the ordinal compiler. -/
def LogicalIndex (B : Bank) (truth : Nat → List Nat → Bool) (i : Nat) (h : Proof) : Prop :=
  ∃ q,h=.D i q ∧ q.degree=0 ∧ (q.sequent B).positive i ∧ q.closed ∧ LogicalValid B truth q

theorem LogicalIndex.raw {B : Bank} {truth : Nat → List Nat → Bool} {i : Nat} {h : Proof}
    (hh : LogicalIndex B truth i h) : RawIndex i h := by
  obtain ⟨q,he,_⟩ := hh
  exact ⟨q,he⟩

theorem LogicalIndex.closed {B : Bank} {truth : Nat → List Nat → Bool} {i : Nat} {h : Proof}
    (hh : LogicalIndex B truth i h) : h.closed := by
  obtain ⟨q,rfl,_,_,hc,_⟩ := hh
  exact hc

theorem LogicalIndex.valid {B : Bank} {truth : Nat → List Nat → Bool} {i : Nat} {h : Proof}
    (hh : LogicalIndex B truth i h) : LogicalValid B truth h := by
  obtain ⟨q,rfl,hd,hp,_,hv⟩ := hh
  exact ⟨hd,hp,hv⟩

theorem LogicalIndex.positive {B : Bank} {truth : Nat → List Nat → Bool} {i : Nat} {h : Proof}
    (hh : LogicalIndex B truth i h) : (h.sequent B).positive i := by
  obtain ⟨q,rfl,_,hp,_⟩ := hh
  exact hp

def OrdinaryRule.logical (B : Bank) : OrdinaryRule → Prop
  | .conj A C | .disj A C _ => A.free=[] ∧ C.free=[]
  | .all A => bindFree A.free=[]
  | .ex A t => bindFree A.free=[] ∧ t.free=[]
  | .closure i t => i<B.operators.length ∧ t.free=[]
  | .cut C => (C.complexCut ∨ C.arithmeticLiteral) ∧ C.free=[]

/-- Actual premises are valid closed proofs of a subset of the
context and the indicated minor sequent. -/
def LogicalChild (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent) (q : Proof) : Prop :=
  LogicalValid B truth q ∧ q.closed ∧ (q.sequent B).Sub Γ

theorem LogicalChild.weaken {B : Bank} {truth : Nat → List Nat → Bool} {Γ Δ : Sequent} {q : Proof}
    (h : LogicalChild B truth Γ q) (hs : Γ.Sub Δ) : LogicalChild B truth Δ q :=
  ⟨h.1,h.2.1,Sequent.sub_trans h.2.2 hs⟩

/-- Logical head invariant, separated from the raw ordinal paths. At a
high head the atom is admitted as the special minor; the other children
may use the actual logical index sequent with that atom removed. -/
def Exposure.good (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent) : Exposure → Prop
  | .ax Δ => ClosedAxValid truth Δ ∧ Δ.Sub Γ
  | .rep q => LogicalChild B truth Γ q
  | .ordinary r p =>
    r.logical B ∧ r.principal.Sub Γ ∧
      ∀ n q,p n=some q → LogicalChild B truth (Γ++r.minor B n) q
  | .high i a s _ p =>
    (∃ t,a=.row i t true ∧ t.free=[]) ∧
      LogicalChild B truth (Γ++[a]) s ∧
      ∀ q, LogicalIndex B truth i q →
        LogicalChild B truth (Γ++(q.sequent B).remove [a]) (p q)

theorem Sequent.sub_refl (Γ : Sequent) : Γ.Sub Γ := fun _ h=>h

theorem Sequent.sub_remove_restore (Γ Δ : Sequent) :
    Γ.Sub (Γ.remove Δ ++ Δ) := by
  intro p hp
  by_cases h : p∈Δ
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl (mem_remove.mpr ⟨hp,h⟩))

theorem Sequent.sub_right (Γ Δ : Sequent) : Δ.Sub (Γ++Δ) :=
  fun _ h=>List.mem_append.mpr (Or.inr h)

theorem Sequent.sub_left (Γ Δ : Sequent) : Γ.Sub (Γ++Δ) :=
  fun _ h=>List.mem_append.mpr (Or.inl h)

theorem Sequent.sub_append_left {Γ Δ : Sequent} (Ξ : Sequent) (h : Γ.Sub Δ) :
    (Γ++Ξ).Sub (Δ++Ξ) := sub_append_pair h (sub_refl Ξ)

theorem Exposure.good_weaken {B : Bank} {truth : Nat → List Nat → Bool} {Γ Δ : Sequent}
    (e : Exposure) (h : e.good B truth Γ) (hsub : Γ.Sub Δ) : e.good B truth Δ := by
  cases e with
  | ax Ξ => exact ⟨h.1,Sequent.sub_trans h.2 hsub⟩
  | rep q => exact h.weaken hsub
  | ordinary r p =>
    exact ⟨h.1,Sequent.sub_trans h.2.1 hsub,fun n q hp=>(h.2.2 n q hp).weaken (Sequent.sub_append_left _ hsub)⟩
  | high i a s E p =>
    exact ⟨h.1,h.2.1.weaken (Sequent.sub_append_left _ hsub),
      fun q hq=>(h.2.2 q hq).weaken (Sequent.sub_append_left _ hsub)⟩

theorem Proof.closedAppend (h : Proof) (hc : h.closed) : h.free=[] := hc

/-- The ordinary initial-rule inference is logically valid at each
literal numeral child. This is independent of the ordinal bound. -/
theorem Proof.initialHeadBase (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (h : Proof) (hv : LogicalValid B truth h) (hc : h.closed)
    (hbase : match h with | .J .. | .R .. | .S .. | .E .. | .D .. => False | _ => True) :
    (h.expose B truth).good B truth (h.sequent B) := by
  cases h with
  | ax Γ =>
    refine ⟨OpenAxValid.closed hv ?_,Sequent.sub_refl Γ⟩
    intro p hp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have hm : v∈(Proof.ax Γ).free := List.mem_flatMap.mpr ⟨p,hp,hv⟩
    rw [hc] at hm
    cases hm
  | conj A C x y =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    refine ⟨⟨hc.1.1.1,hc.1.1.2⟩,?_,?_⟩
    · intro p hp; have he := List.mem_singleton.mp hp; subst p; simp [Proof.sequent]
    · intro n q hp
      cases n with
      | zero =>
        have he : x=q := Option.some.inj hp
        subst q
        refine ⟨hv.1,hc.1.2,?_⟩
        intro p hm
        by_cases ht : p=A
        · subst p; simp [Proof.sequent,OrdinaryRule.minor]
        · simp [Proof.sequent,OrdinaryRule.minor,Sequent.mem_remove,hm,ht]
      | succ n =>
        cases n with
        | zero =>
          have he : y=q := Option.some.inj hp
          subst q
          refine ⟨hv.2,hc.2,?_⟩
          intro p hm
          by_cases ht : p=C
          · subst p; simp [Proof.sequent,OrdinaryRule.minor]
          · simp [Proof.sequent,OrdinaryRule.minor,Sequent.mem_remove,hm,ht]
        | succ n => cases hp
  | disj A C r h =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    refine ⟨⟨hc.1.1,hc.1.2⟩,?_,?_⟩
    · intro p hp; have he := List.mem_singleton.mp hp; subst p; simp [Proof.sequent]
    · intro n q hp
      cases n with
      | zero =>
        have he : h=q := Option.some.inj hp
        subst q
        refine ⟨hv,hc.2,?_⟩
        intro p hm
        by_cases ht : p=(if r then C else A)
        · simp [Proof.sequent,OrdinaryRule.minor,ht]
        · simp [Proof.sequent,OrdinaryRule.minor,Sequent.mem_remove,hm,ht]
      | succ n => cases hp
  | all A h =>
    change bindFree (A.free++h.free)=[] at hc
    have hscope : ∀ n∈A.free++h.free,n=0 := by
      intro n hn
      cases n with
      | zero => rfl
      | succ n => have he := mem_bindFree.mpr hn; rw [hc] at he; cases he
    have ha : bindFree A.free=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hm
      have he := hscope (v+1) (List.mem_append.mpr (Or.inl (mem_bindFree.mp hm)))
      omega
    refine ⟨ha,?_,?_⟩
    · intro p hp; have he := List.mem_singleton.mp hp; subst p; simp [Proof.sequent]
    · intro n q hp
      have he : h.subst (argSub (.num n))=q := Option.some.inj hp
      subst q
      obtain ⟨hvalid,hsub⟩ := h.initialLogicalSubst B hB truth hv.1 hv.2.1 (argSub (.num n))
      refine ⟨hvalid,Proof.closedNumeral (fun k hk=>hscope k (List.mem_append.mpr (Or.inr hk))) n,?_⟩
      intro p hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (hsub p hm)
      by_cases ht : r=A
      · subst r; simp [Proof.sequent,OrdinaryRule.minor,Formula.at]
      · have hfree : 0∉r.free := fun hg=>hv.2.2 (List.mem_flatMap.mpr ⟨r,Sequent.mem_remove.mpr ⟨hr,by simpa using ht⟩,hg⟩)
        have he : r.subst (argSub (.num n))=r.rename dropRen := by
          rw [Formula.rename_as_subst]
          apply Formula.subst_congr
          intro k hk
          cases k with
          | zero => exact False.elim (hfree hk)
          | succ k => rfl
        rw [he]
        apply List.mem_append.mpr
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨r,Sequent.mem_remove.mpr ⟨hr,by simpa using ht⟩,rfl⟩)) |> Or.inl
  | ex A t h =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    refine ⟨⟨hc.1.1,hc.1.2⟩,?_,?_⟩
    · intro p hp; have he := List.mem_singleton.mp hp; subst p; simp [Proof.sequent]
    · intro n q hp
      cases n with
      | zero =>
        have he : h=q := Option.some.inj hp
        subst q
        refine ⟨hv,hc.2,?_⟩
        intro p hm
        by_cases ht : p=A.at t
        · simp [Proof.sequent,OrdinaryRule.minor,ht]
        · simp [Proof.sequent,OrdinaryRule.minor,Sequent.mem_remove,hm,ht]
      | succ n => cases hp
  | closure i t h =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    refine ⟨⟨hv.1,hc.1⟩,?_,?_⟩
    · intro p hp; have he := List.mem_singleton.mp hp; subst p; simp [Proof.sequent]
    · intro n q hp
      cases n with
      | zero =>
        have he : h=q := Option.some.inj hp
        subst q
        refine ⟨hv.2,hc.2,?_⟩
        intro p hm
        by_cases ht : p=(B.operator i).at t
        · simp [Proof.sequent,OrdinaryRule.minor,ht]
        · simp [Proof.sequent,OrdinaryRule.minor,Sequent.mem_remove,hm,ht]
      | succ n => cases hp
  | ind F t =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    have ht : t=.num (t.eval (fun _=>0)) := by cases t <;> simp_all [NTerm.free,NTerm.eval]
    refine ⟨inductionLogical B truth F _,inductionClosed F _ hc.1,?_⟩
    rw [ht] at *
    exact inductionSequent B F _
  | least i F t =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    refine ⟨⟨t,rfl,hc.2⟩,?_,?_⟩
    · refine ⟨ClosedAxValid.toOpen (Or.inl ⟨.row i t false,by simp,by simp [Formula.neg],rfl⟩),by simp [Proof.closed,Proof.free,Sequent.free,Formula.free,hc.2],?_⟩
      intro p hp
      simp only [Proof.sequent,List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl|rfl <;> simp [Proof.sequent]
    · intro q hq
      obtain ⟨r,rfl,hd,hp,hcr,hvr⟩ := hq
      refine ⟨⟨?_,⟨r,rfl,hd,hp,hcr⟩,⟨hd,hp,hvr⟩⟩,?_,?_⟩
      · intro p hp
        have he := List.mem_singleton.mp hp; subst p
        simp [Formula.pos]
      · change r.free=[] at hcr
        simp [Proof.closed,Proof.free,Sequent.free,Formula.free,hc.1,hc.2,hcr]
      · intro p hm
        simp only [Proof.sequent,Sequent.selectedReplace,List.mem_cons,List.mem_append,List.mem_map,List.mem_nil_iff,or_false] at hm ⊢
        rcases hm with rfl|(hm|⟨a,ha,rfl⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr hm
        · subst a; simp [Formula.replace]
  | J C n h | R C x y | S i F Pi h | E h | D i h => cases hbase

#print axioms Proof.initialHeadBase

end ParameterFreeReaders.Buchholz.ID
