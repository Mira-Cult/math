import OrdinalAnalysisExamples.OrdinalRankCoverage

/-! Actual ordinary rank bound for private work versus question rank,
with a sharp explicit family (Article 1 Proposition 6.2). -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.PrivateWork
open Ordinal Order
open OrdinalProperties.OrdinalRank
open Classical

inductive Kind (A : Type)
  | stop
  | privateStep (next : A)
  | question

structure Protocol (A : Type) where
  edge : A → A → Prop
  wf : WellFounded edge
  kind : A → Kind A
  terminal : ∀ a, kind a = .stop → ∀ x, ¬edge x a
  privateChild : ∀ a b, kind a = .privateStep b → ∀ x, edge x a ↔ x=b
  nonempty : ∀ a, kind a = .question → ∃ b, edge b a

variable {A : Type}

noncomputable def questionRank (P : Protocol A) (a : A) : Ordinal.{0} :=
  P.wf.fix (C := fun _ => Ordinal.{0}) (fun a rec => match P.kind a with
    | .stop => (0 : Ordinal.{0})
    | .privateStep _ =>
      ⨆ b : {b // P.edge b a}, rec b.val b.property
    | .question =>
      ⨆ b : {b // P.edge b a}, Order.succ (rec b.val b.property)) a

theorem questionRankEq (P : Protocol A) (a : A) :
    questionRank P a = match P.kind a with
      | .stop => (0 : Ordinal.{0})
      | .privateStep _ => ⨆ b : {b // P.edge b a}, questionRank P b.val
      | .question => ⨆ b : {b // P.edge b a}, Order.succ (questionRank P b.val) := by
  unfold questionRank
  rw [WellFounded.fix_eq]

theorem privateRankEq (P : Protocol A) {a b : A}
    (h : P.kind a = .privateStep b) :
    questionRank P a = questionRank P b := by
  rw [questionRankEq,h]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    have eq : x.val = b := (P.privateChild a b h x.val).mp x.property
    rw [eq]
  · exact Ordinal.le_iSup (fun x : {x // P.edge x a} => questionRank P x.val) ⟨b,(P.privateChild a b h b).mpr rfl⟩

theorem limitBound {a b : Ordinal.{0}} (h : a < ω*(b+1)) :
    Order.succ a < ω*(b+1) := by
  have limit := Ordinal.isSuccLimit_mul_left isSuccLimit_omega0
    (show 0 < b+1 by exact (zero_le : (0 : Ordinal.{0}) ≤ b).trans_lt (lt_add_one b))
  exact (Order.isSuccPrelimit_iff_succ_lt.mp limit.isSuccPrelimit) a h

theorem fullRankBound (P : Protocol A) :
    let := P.wf
    ∀ a, questionRank P a ≤ WellFounded.rank P.edge a ∧
      WellFounded.rank P.edge a < ω * (questionRank P a + 1) := by
  change ∀ a, questionRank P a ≤ @WellFounded.rank A P.edge P.wf a ∧ @WellFounded.rank A P.edge P.wf a < ω * (questionRank P a + 1)
  letI := P.wf
  intro a
  induction a using P.wf.induction with
  | h a ih =>
    cases hk : P.kind a with
    | stop =>
      have fullzero : WellFounded.rank P.edge a = 0 := by
        rw [WellFounded.rank_eq]
        apply (Ordinal.iSup_eq_zero_iff).mpr
        intro x
        exact False.elim (P.terminal _ hk x.val x.property)
      rw [questionRankEq,hk,fullzero]
      simp
    | privateStep b =>
      have edge := (P.privateChild a b hk b).mpr rfl
      have full : WellFounded.rank P.edge a = Order.succ (WellFounded.rank P.edge b) := by
        rw [WellFounded.rank_eq]
        apply le_antisymm
        · apply Ordinal.iSup_le
          intro x
          have eq := (P.privateChild a b hk x.val).mp x.property
          rw [eq]
        · exact Ordinal.le_iSup (fun x : {x // P.edge x a} => Order.succ (WellFounded.rank P.edge x.val)) ⟨b,edge⟩
      rw [privateRankEq P hk,full]
      exact ⟨(ih b edge).1.trans (Order.le_succ _),limitBound (ih b edge).2⟩
    | question =>
      have qr : questionRank P a = ⨆ x : {x // P.edge x a},
          Order.succ (questionRank P x.val) := by rw [questionRankEq,hk]
      constructor
      · rw [qr,WellFounded.rank_eq]
        apply Ordinal.iSup_le
        intro x
        exact (Order.succ_le_succ ((ih x.val x.property).1)).trans (Ordinal.le_iSup _ x)
      · have upper : WellFounded.rank P.edge a ≤ ω*questionRank P a := by
          rw [WellFounded.rank_eq]
          apply Ordinal.iSup_le
          intro x
          have bound := limitBound (ih x.val x.property).2
          have child : questionRank P x.val + 1 ≤ questionRank P a := by
            rw [qr]
            exact Ordinal.le_iSup _ x
          exact bound.le.trans (mul_le_mul_right child ω)
        exact upper.trans_lt (mul_lt_mul_of_pos_left (lt_add_one _) omega0_pos)

/-- A countable carrier whenever the ceiling is countable. -/
abbrev State (ceiling : Ordinal.{0}) := (ceiling+1).ToType × Nat

noncomputable def level {ceiling : Ordinal.{0}} (x : State ceiling) : Ordinal.{0} :=
  (x.1 : Ordinal.{0})

theorem levelLe {ceiling : Ordinal.{0}} (x : State ceiling) : level x ≤ ceiling := by
  apply lt_add_one_iff.mp
  exact (Ordinal.ToType.toOrd x.1).property

noncomputable def atLevel (ceiling a : Ordinal.{0}) (le : a ≤ ceiling) (n : Nat) :
    State ceiling :=
  (Ordinal.ToType.mk ⟨a,lt_add_one_iff.mpr le⟩,n)

@[simp] theorem atLevel_value (ceiling a : Ordinal.{0}) (le : a ≤ ceiling) (n : Nat) :
    level (atLevel ceiling a le n) = a :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨a,lt_add_one_iff.mpr le⟩)

@[simp] theorem atLevel_delay (ceiling a : Ordinal.{0}) (le : a ≤ ceiling) (n : Nat) :
    (atLevel ceiling a le n).2 = n := rfl


def sharpEdge {ceiling : Ordinal.{0}} (y x : State ceiling) : Prop :=
  if x.2 = 0 then level y < level x else y.1 = x.1 ∧ y.2+1=x.2

noncomputable def sharpLabel {ceiling : Ordinal.{0}} (x : State ceiling) : Ordinal.{0} :=
  ω*level x + x.2

theorem sharpDrops {ceiling : Ordinal.{0}} {x y : State ceiling} (h : sharpEdge y x) :
    sharpLabel y < sharpLabel x := by
  unfold sharpEdge at h
  by_cases z : x.2 = 0
  · have lt := (ite_eq_left z : (if x.2=0 then level y < level x else y.1=x.1 ∧ y.2+1=x.2) = _)
    rw [lt] at h
    have sm : ω*level y + y.2 < ω*(level y+1) := by
      rw [mul_add_one]
      exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
    have le : level y+1 ≤ level x := (add_one_le_iff).mpr h
    have up := mul_le_mul_right le (ω : Ordinal.{0})
    simp [sharpLabel,z]
    exact sm.trans_le up
  · rw [ite_eq_right z] at h
    obtain ⟨eq,elapsed⟩ := h
    have eqLevel : level y = level x := congrArg (fun n : (ceiling+1).ToType => (n : Ordinal.{0})) eq
    simp only [sharpLabel,eqLevel]
    exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (show y.2 < x.2 by omega))

theorem sharpWF (ceiling : Ordinal.{0}) : WellFounded (@sharpEdge ceiling) :=
  Subrelation.wf (fun h => sharpDrops h) (InvImage.wf sharpLabel Ordinal.lt_wf)

noncomputable def sharpProtocol (ceiling : Ordinal.{0}) : Protocol (State ceiling) where
  edge := sharpEdge
  wf := sharpWF ceiling
  kind x :=
    if x.2 = 0 then if level x=0 then .stop else .question
    else .privateStep (x.1,x.2-1)
  terminal := by
    intro a hk x
    unfold sharpEdge
    split at hk
    · rename_i z
      split at hk
      · rename_i eq
        simp [z,eq]
      · contradiction
    · contradiction
  privateChild := by
    intro a b hk x
    split at hk
    · split at hk <;> contradiction
    · rename_i z
      have eq : b = (a.1,a.2-1) := by cases hk; rfl
      subst b
      simp [sharpEdge,z,Prod.ext_iff]
      omega
  nonempty := by
    intro a hk
    split at hk
    · rename_i z
      split at hk
      · contradiction
      · rename_i nz
        exact ⟨atLevel ceiling 0 zero_le 0,by simp [sharpEdge,z,pos_iff_ne_zero.mpr nz]⟩
    · contradiction

theorem sharpLocal {ceiling : Ordinal.{0}} (a : State ceiling) (d : Ordinal.{0})
    (small : d < sharpLabel a) : ∃ x, sharpEdge x a ∧ d ≤ sharpLabel x := by
  by_cases z : a.2 = 0
  · have dlt : d < ω*level a := by simpa [sharpLabel,z] using small
    have i : d/ω < level a := (lt_mul_iff_div_lt omega0_ne_zero).mp dlt
    obtain ⟨n,en⟩ := lt_omega0.mp (mod_lt d omega0_ne_zero)
    let x : State ceiling := atLevel ceiling (d/ω) (i.le.trans (levelLe a)) n
    refine ⟨x,by simp [sharpEdge,x,z,i],?_⟩
    simp only [sharpLabel,x,atLevel_value,atLevel_delay]
    rw [← en,div_add_mod]
  · let x : State ceiling := (a.1,a.2-1)
    refine ⟨x,by simp [sharpEdge,x,z]; omega,?_⟩
    have eq : (a.2-1 : Nat)+1=a.2 := by omega
    have eqO : (↑(a.2-1) : Ordinal.{0})+1=a.2 := by exact_mod_cast eq
    apply lt_add_one_iff.mp
    change d < (ω*level a + ↑(a.2-1))+1
    rw [add_assoc,eqO]
    exact small

theorem sharpFullRank (ceiling : Ordinal.{0}) :
    let := sharpWF ceiling
    ∀ a : State ceiling, WellFounded.rank sharpEdge a = sharpLabel a := by
  letI := sharpWF ceiling
  exact rankExact sharpLabel (fun h => sharpDrops h) sharpLocal

theorem sharpQuestionRank (ceiling : Ordinal.{0}) (a : State ceiling) :
    questionRank (sharpProtocol ceiling) a = level a := by
  induction a using (sharpWF ceiling).induction with
  | h a ih =>
    rw [questionRankEq]
    by_cases z : a.2=0
    · by_cases eq : level a=0
      · simp [sharpProtocol,z,eq]
      · simp only [sharpProtocol,z,eq,ite_true,ite_false]
        change (⨆ x : {x // sharpEdge x a}, Order.succ (questionRank (sharpProtocol ceiling) x.val)) = level a
        apply le_antisymm
        · apply Ordinal.iSup_le
          intro x
          rw [ih x.val x.property]
          have smaller := x.property
          simp [sharpEdge,z] at smaller
          exact Order.succ_le_iff.mpr smaller
        · apply le_of_not_gt
          intro low
          let x : State ceiling := atLevel ceiling _ (low.le.trans (levelLe a)) 0
          have hx : sharpEdge x a := by unfold sharpEdge; rw [ite_eq_left z]; simpa only [x,atLevel_value] using low
          have ge := Ordinal.le_iSup (fun b : {b // sharpEdge b a} =>
            Order.succ (questionRank (sharpProtocol ceiling) b.val)) ⟨x,hx⟩
          rw [ih _ hx] at ge
          simp only [x,atLevel_value] at ge
          exact (not_lt_of_ge ge) (Order.lt_succ _)
    · simp only [sharpProtocol, z, ite_false]
      change (⨆ x : {x // sharpEdge x a}, questionRank (sharpProtocol ceiling) x.val) = level a
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro x
        rw [ih x.val x.property]
        have eq := x.property
        simp [sharpEdge,z] at eq
        change level x.val ≤ level a
        have eql : level x.val = level a := congrArg (fun n : (ceiling+1).ToType => (n : Ordinal.{0})) eq.1
        rw [eql]
      · let x : State ceiling := (a.1,a.2-1)
        have hx : sharpEdge x a := by simp [sharpEdge,z,x]; omega
        have ge := Ordinal.le_iSup (fun b : {b // sharpEdge b a} =>
          questionRank (sharpProtocol ceiling) b.val) ⟨x,hx⟩
        rw [ih _ hx] at ge
        simpa [x,level] using ge

theorem sharpSup (ξ : Ordinal.{0}) :
    let := sharpWF ξ
    (∀ n, questionRank (sharpProtocol ξ) (atLevel ξ ξ le_rfl n) = ξ) ∧
    (⨆ n : Nat, WellFounded.rank sharpEdge (atLevel ξ ξ le_rfl n)) = ω*(ξ+1) := by
  letI := sharpWF ξ
  refine ⟨fun n => by rw [sharpQuestionRank,atLevel_value],?_⟩
  have eq : (fun n : Nat => WellFounded.rank sharpEdge (atLevel ξ ξ le_rfl n)) =
      (fun n : Nat => ω*ξ+n) := by
    funext n; rw [sharpFullRank]; simp [sharpLabel]
  rw [eq,iSup_add_natCast,mul_add_one]

theorem sharpStateCountable (ξ : Ordinal.{0}) [Countable ξ.ToType] :
    Countable (State ξ) := by
  have card : ξ.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_toType]
    exact Cardinal.mk_le_aleph0
  have c : Countable (ξ+1).ToType := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_toType,card_add_one]
    have le : ξ.card+1 ≤ Cardinal.aleph0+1 := add_le_add card le_rfl
    simpa using le
  letI := c
  infer_instance

/-- Unroll the graph into the genuine tree of finite histories, retaining
all replies. Its rooted carrier is countable whenever the states are. -/
def current (root : A) : List A → A
  | [] => root
  | x :: _ => x

def historyValid (P : Protocol A) (root : A) : List A → Prop
  | [] => True
  | a::p => historyValid P root p ∧ P.edge a (current root p)

abbrev History (P : Protocol A) (root : A) := {p : List A // historyValid P root p}

def historyEdge (P : Protocol A) (root : A) (y x : History P root) : Prop :=
    ∃ a, y.val = a::x.val

theorem historyDrop {P : Protocol A} {root : A} {x y : History P root}
    (e : historyEdge P root y x) :
    P.edge (current root y.val) (current root x.val) := by
  obtain ⟨a,eq⟩ := e
  have ok := y.property
  rw [eq] at ok ⊢
  exact ok.2

def extend {P : Protocol A} {root : A} (x : History P root) (a : A)
    (edge : P.edge a (current root x.val)) : History P root :=
  ⟨a::x.val,x.property,edge⟩

theorem historyWF (P : Protocol A) (root : A) : WellFounded (historyEdge P root) :=
  Subrelation.wf (fun e => historyDrop e) (InvImage.wf _ P.wf)

noncomputable def historyKind (P : Protocol A) (root : A) (x : History P root) : Kind (History P root) :=
  match hk : P.kind (current root x.val) with
  | .stop => .stop
  | .question => .question
  | .privateStep a => .privateStep (extend x a ((P.privateChild _ _ hk a).mpr rfl))

noncomputable def historyProtocol (P : Protocol A) (root : A) : Protocol (History P root) where
  edge := historyEdge P root
  wf := historyWF P root
  kind := historyKind P root
  terminal := by
    intro a h y e
    have d := historyDrop e
    unfold historyKind at h
    split at h
    · rename_i eq
      exact P.terminal _ eq _ d
    · contradiction
    · contradiction
  privateChild := by
    intro a b h y
    unfold historyKind at h
    split at h
    · contradiction
    · contradiction
    · rename_i nxt eq
      have eb : b = extend a nxt ((P.privateChild _ _ eq nxt).mpr rfl) := by cases h; rfl
      subst b
      constructor
      · intro e
        obtain ⟨v,hv⟩ := e
        have d := historyDrop (show historyEdge P root y a from ⟨v,hv⟩)
        rw [hv] at d
        have eqv := (P.privateChild _ _ eq _).mp d
        change v = nxt at eqv
        subst v
        exact Subtype.ext hv
      · rintro rfl
        exact ⟨nxt,rfl⟩
  nonempty := by
    intro a h
    unfold historyKind at h
    split at h
    · contradiction
    · rename_i eq
      obtain ⟨v,e⟩ := P.nonempty _ eq
      exact ⟨extend a v e,v,rfl⟩
    · contradiction

theorem historyRank (P : Protocol A) (root : A) :
    letI := P.wf
    letI := historyWF P root
    ∀ x : History P root,
      WellFounded.rank (historyEdge P root) x =
        WellFounded.rank P.edge (current root x.val) := by
  letI := P.wf
  letI := historyWF P root
  apply rankExact
  · exact fun e => WellFounded.rank_lt_of_rel (historyDrop e)
  · intro x d sm
    rw [WellFounded.rank_eq] at sm
    obtain ⟨⟨a,e⟩,lt⟩ := Ordinal.lt_iSup_iff.mp sm
    exact ⟨extend x a e,⟨a,rfl⟩,Order.lt_succ_iff.mp lt⟩

theorem historyQuestionRank (P : Protocol A) (root : A) (x : History P root) :
    questionRank (historyProtocol P root) x = questionRank P (current root x.val) := by
  induction x using (historyWF P root).induction with
  | h x ih =>
    cases hk : P.kind (current root x.val) with
    | stop =>
      have h : (historyProtocol P root).kind x = .stop := by
        change historyKind P root x = .stop
        unfold historyKind
        split <;> simp_all
      rw [questionRankEq P,hk,questionRankEq (historyProtocol P root),h]
    | question =>
      have h : (historyProtocol P root).kind x = .question := by
        change historyKind P root x = .question
        unfold historyKind
        split <;> simp_all
      rw [questionRankEq P,hk,questionRankEq (historyProtocol P root),h]
      change (⨆ y : {y // historyEdge P root y x},
        Order.succ (questionRank (historyProtocol P root) y.val)) =
        (⨆ a : {a // P.edge a (current root x.val)}, Order.succ (questionRank P a.val))
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro y
        rw [ih y.val y.property]
        exact Ordinal.le_iSup (fun a : {a // P.edge a (current root x.val)} =>
          Order.succ (questionRank P a.val)) ⟨current root y.val.val,historyDrop y.property⟩
      · apply Ordinal.iSup_le
        intro y
        let a := extend x y.val y.property
        have e : historyEdge P root a x := ⟨y.val,rfl⟩
        have ge := Ordinal.le_iSup (fun z : {z // historyEdge P root z x} =>
          Order.succ (questionRank (historyProtocol P root) z.val)) ⟨a,e⟩
        rw [ih _ e] at ge
        exact ge
    | privateStep a =>
      have edge := (P.privateChild _ _ hk a).mpr rfl
      have h : (historyProtocol P root).kind x = .privateStep (extend x a edge) := by
        change historyKind P root x = .privateStep (extend x a edge)
        unfold historyKind
        split <;> simp_all
      rw [privateRankEq _ h,privateRankEq _ hk,ih _ ⟨a,rfl⟩]
      rfl

theorem sharpRootedTrees (ξ : Ordinal.{0}) [Countable ξ.ToType] :
    letI := sharpWF ξ
    let P := sharpProtocol ξ
    (∀ n : Nat, questionRank (historyProtocol P (atLevel ξ ξ le_rfl n)) ⟨[],trivial⟩ = ξ) ∧
    (∀ n : Nat, Countable (History P (atLevel ξ ξ le_rfl n))) ∧
    (⨆ n : Nat, @WellFounded.rank _ (historyEdge P (atLevel ξ ξ le_rfl n))
      (historyWF P (atLevel ξ ξ le_rfl n)) ⟨[],trivial⟩) = ω*(ξ+1) := by
  letI := sharpWF ξ
  let P := sharpProtocol ξ
  refine ⟨?_,?_,?_⟩
  · intro n; rw [historyQuestionRank]; exact (sharpSup ξ).1 n
  · intro n
    letI := sharpStateCountable ξ
    infer_instance
  · have eq : (fun n : Nat => @WellFounded.rank _ (historyEdge P (atLevel ξ ξ le_rfl n))
        (historyWF P (atLevel ξ ξ le_rfl n)) ⟨[],trivial⟩) =
        (fun n : Nat => WellFounded.rank sharpEdge (atLevel ξ ξ le_rfl n)) := by
      funext n
      exact historyRank P _ ⟨[],trivial⟩
    rw [eq]
    exact (sharpSup ξ).2

#print axioms sharpRootedTrees
#print axioms fullRankBound
#print axioms sharpSup
end OrdinalProperties.PrivateWork
