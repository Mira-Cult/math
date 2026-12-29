import MarkerPrefixSound
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model
noncomputable section
variable {B : Base}

theorem chainNoPadding (I : Interface) (q : Nat) (G : Nat)
    (h : Chain B.table (beforeCodePR I q) G) :
    ∀ a : Q B, chainRange B G a →
      validM I q a ≠ Aperture.PRA.Z ∧ Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z) ≤ₚ a := by
  -- The invalid numerical block and the two distinguished initial
  -- codes cannot support a descending source-internal stream.
  let Valid (a : Q B) := validM I q a ≠ Aperture.PRA.Z
  let Low (a : Q B) := Aperture.PRA.LTh a (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z))
  have hv : Predicate B Valid := by
    apply qfBridge
    unfold Valid validM
    pra_matrix
  have hl : Predicate B Low := by
    apply qfBridge
    unfold Low Aperture.PRA.LTh Aperture.PRA.LEq Aperture.PRA.subM
    pra_matrix
  have hr := chainRangePredicate B G
  have noneInvalid : ∀ a : Q B, ¬ (chainRange B G a ∧ ¬ Valid a) := by
    apply strongQ (P:=fun a : Q B => ¬ (chainRange B G a ∧ ¬ Valid a))
      (Form.neg (Form.conj hr (Form.neg hv)))
    intro a ih ha
    obtain ⟨i,t,ht,eq⟩ := ha.1
    obtain ⟨u,hu,he⟩ := graphStep B G (beforeCodePR I q) h i t ht
    rw [eq] at he
    have hz : validM I q a = Aperture.PRA.Z := Classical.byContradiction ha.2
    obtain ⟨hz',lt⟩ := beforeInvalid I q _ _ he hz
    exact ih _ ((praLtBridge _ _).mp lt) ⟨⟨i.succ,u,hu,rfl⟩,fun e => e hz'⟩
  have noneLow : ∀ a : Q B, ¬ (chainRange B G a ∧ Low a) := by
    apply strongQ (P:=fun a : Q B => ¬ (chainRange B G a ∧ Low a)) (Form.neg (Form.conj hr hl))
    intro a ih ha
    obtain ⟨i,t,ht,eq⟩ := ha.1
    obtain ⟨u,hu,he⟩ := graphStep B G (beforeCodePR I q) h i t ht
    rw [eq] at he
    have hv' : Valid a := Classical.byContradiction (fun e => noneInvalid a ⟨ha.1,e⟩)
    rcases beforeLow I q _ _ he hv' ha.2 with bad|lt
    · exact noneInvalid _ ⟨⟨i.succ,u,hu,rfl⟩,fun e => e bad⟩
    · have low' : Low (Numerics.lit B u) :=
        (praLtBridge _ _).mpr (lt_trans ((praLtBridge _ _).mp lt) ((praLtBridge _ _).mp ha.2))
      exact ih _ ((praLtBridge _ _).mp lt) ⟨⟨i.succ,u,hu,rfl⟩,low'⟩
  intro a ha
  refine ⟨Classical.byContradiction (fun e => noneInvalid a ⟨ha,e⟩),?_⟩
  rcases Aperture.PRA.Exec.leOrLt (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z)) a with le|lt
  · exact le
  · exact False.elim (noneLow a ⟨ha,lt⟩)

theorem qvalRange (G : Nat) (h : Single B.table G) (i : Q B) :
    chainRange B G (qval G h i) := by
  have hv := qvalRecord G h i
  exact ⟨raw i,raw (qval G h i),hv,lit_raw _⟩

structure WordStream (B : Base) (I : Interface) (q : Nat) where
  graph : Nat
  single : Single B.table graph
  live : ∀ i, ck I (rawN (qval graph single i)) (Aperture.PRA.lit q) ≠ Aperture.PRA.Z
  desc : ∀ i, Aperture.PRA.at2 indexComparePR (rawN (qval graph single (Numerics.S i))) (rawN (qval graph single i)) = Aperture.PRA.O

def WordStream.word {I : Interface} {q : Nat} (D : WordStream B I q) (i : Q B) :=
  rawN (qval D.graph D.single i)

def chainWords (I : Interface) (q G : Nat) (h : Chain B.table (beforeCodePR I q) G) : WordStream B I q where
  graph := G
  single := h.1
  live i := by
    obtain ⟨hv,hle⟩ := chainNoPadding I q G h _ (qvalRange G h.1 i)
    exact highValid I q _ hv hle
  desc i := by
    have he := qvalStep G (beforeCodePR I q) h i
    obtain ⟨hv,hle⟩ := chainNoPadding I q G h _ (qvalRange G h.1 i)
    obtain ⟨hv',hle'⟩ := chainNoPadding I q G h _ (qvalRange G h.1 (Numerics.S i))
    exact beforeHigh I q _ _ he hv' hv hle' hle

variable {I : Interface} {q : Nat}
def Eventual (D : WordStream B I q) (p : Q B) :=
  ∃ n, ∀ i, n ≤ i → IsPrefix p (D.word i)

theorem eventualWitness (D : WordStream B I q) : Predicate B (Eventual D) := by
  unfold Eventual
  apply someQ
  apply allQ
  apply Form.arr
  · exact witnessLe ((Term.here B (ext .nat base)).old) (Term.here B _)
  · refine witnessedQVal (P := fun (y : NumTm × (NumTm × (NumTm × Unit))) x => IsPrefix (Numerics.lit B y.2.2.1) (rawN x)) (((root.next _).next _).next _) D.graph D.single (Term.here B _) ?_
    exact witnessPrefix ((Term.here B base).old.old.old) (witnessRaw (Term.here B _))

theorem prefixEventualValid (D : WordStream B I q) (p : Q B) (hp : Eventual D p) :
    ck I p (Aperture.PRA.lit q) ≠ Aperture.PRA.Z := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨hw,hs⟩ := hn n (le_refl _)
  exact validPrefix I p _ _ (D.live n) ((praLeBridge _ _).mpr hw)
    (fun j hj => hs _ ((praLtBridge _ _).mp hj))

def nextIndex (D : WordStream B I q) (p i : Q B) :=
  Aperture.PRA.F (Aperture.PRA.Rows.slot (Aperture.PRA.Rows.width p) (D.word i))

theorem witnessNextIndex {Y : Type} {a : Y → Assign.Map}
    {i p x : Y → Q B} (D : WordStream B I q) (rich : Rich a)
    (ti : Term a i) (tp : Term a p) (tx : Term a x) :
    Form B.table a (fun y => nextIndex D (p y) (i y) = x y) := by
  refine witnessedQVal (P := fun y v => Aperture.PRA.F (Aperture.PRA.Rows.slot (Aperture.PRA.Rows.width (p y)) (rawN v)) = x y) rich D.graph D.single ti ?_
  exact same
    (termPRA1 first (witnessSlot (witnessWidth tp.old) (witnessRaw (Term.here B _)))) tx.old

theorem nextIndexPredicate (D : WordStream B I q) (p n : Q B) :
    Predicate B (fun x => ∃ i, n ≤ i ∧ nextIndex D p i = x) := by
  apply someQ
  apply Form.conj
  · exact witnessLe (Term.fixed ((root.next _).next _) n) (Term.here B _)
  · exact witnessNextIndex D ((root.next _).next _) (Term.here B _) (Term.fixed ((root.next _).next _) p) ((Term.here B base).old)

theorem nextIndexConstantPredicate (D : WordStream B I q) (p x : Q B) :
    Predicate B (fun i => nextIndex D p i = x) :=
  witnessNextIndex D (root.next _) (Term.here B _) (Term.fixed (root.next _) p) (Term.fixed (root.next _) x)

theorem sharedFromPrefix (p a b : Q B) (ha : IsPrefix p a) (hb : IsPrefix p b) :
    ∀ j, Aperture.PRA.LTh j (Aperture.PRA.Rows.width p) →
      Aperture.PRA.F (Aperture.PRA.Rows.slot j a) = Aperture.PRA.F (Aperture.PRA.Rows.slot j b) := by
  intro j hj
  have he := (ha.2 j ((praLtBridge _ _).mp hj)).symm.trans (hb.2 j ((praLtBridge _ _).mp hj))
  exact congrArg Aperture.PRA.F he

theorem extendsAfter (D : WordStream B I q) (p : Q B)
    (n : Q B) (hn : ∀ i, n ≤ i → IsPrefix p (D.word i)) :
    ∀ i, Numerics.S n ≤ i → Aperture.PRA.LTh (Aperture.PRA.Rows.width p) (Aperture.PRA.Rows.width (D.word i)) := by
  intro i hi
  rcases Numerics.split i with e|⟨u,e⟩
  · rw [e] at hi
    exact False.elim (no_lt_zero n hi)
  · have hu : n ≤ u := by
      rw [e] at hi
      exact Aperture.PRA.lePred (by simpa only [praSucc] using ((praLeBridge _ _).mpr hi)) |> (praLeBridge _ _).mp
    have h₁ := hn u hu
    have h₂ := hn (Numerics.S u) (le_trans hu (le_s _))
    rw [e]
    exact smallerExtends _ _ _ ((praLeBridge _ _).mpr h₂.1) ((praLeBridge _ _).mpr h₁.1)
      (sharedFromPrefix p _ _ h₂ h₁) (D.desc u)

#print axioms eventualWitness
#print axioms extendsAfter

theorem eventualChild (D : WordStream B I q) (p : Q B) (hp : Eventual D p) :
    ∃ r : Q B, Eventual D (snoc p r) := by
  obtain ⟨n,hn⟩ := hp
  let m := Numerics.S n
  have ext : ∀ i, m ≤ i →
      Aperture.PRA.LTh (Aperture.PRA.Rows.width p) (Aperture.PRA.Rows.width (D.word i)) :=
    extendsAfter D p n hn
  have minExists : ∃ x : Q B, ∃ i, m ≤ i ∧ nextIndex D p i = x :=
    ⟨nextIndex D p m,m,le_refl _,rfl⟩
  obtain ⟨x,⟨i,hi,hx⟩,hmin⟩ := leastWitness _ (nextIndexPredicate D p m) minExists
  have stable : ∀ j, i ≤ j → nextIndex D p j = x := by
    apply tailInduction (fun j => nextIndex D p j = x) (nextIndexConstantPredicate D p x) i hx
    intro j hj he
    have hmj := le_trans hi hj
    have hmj' := le_trans hmj (le_s _)
    have hnj : n ≤ j := le_trans (le_s _) hmj
    have hnj' : n ≤ Numerics.S j := le_trans hnj (le_s _)
    have hc := smallerNextIndex (D.word (Numerics.S j)) (D.word j) (Aperture.PRA.Rows.width p)
      (ext _ hmj') (ext _ hmj) (sharedFromPrefix p _ _ (hn _ hnj') (hn _ hnj)) (D.desc j)
    have le : nextIndex D p (Numerics.S j) ≤ x := by
      rw [← he]
      exact (praLeBridge _ _).mp hc
    rcases trichotomy (nextIndex D p (Numerics.S j)) x with lt|e|gt
    · exact False.elim (hmin _ lt ⟨_,hmj',rfl⟩)
    · exact e
    · exact False.elim (not_lt le gt)
  let r := Aperture.PRA.Rows.slot (Aperture.PRA.Rows.width p) (D.word i)
  refine ⟨r,i,?_⟩
  intro j hj
  have hmj := le_trans hi hj
  have ni : n ≤ i := le_trans (le_s _) hi
  have nj : n ≤ j := le_trans (le_s _) hmj
  have hpi := hn i ni
  have hpj := hn j nj
  have heq : Aperture.PRA.F r = Aperture.PRA.F (Aperture.PRA.Rows.slot (Aperture.PRA.Rows.width p) (D.word j)) := by
    change nextIndex D p i = nextIndex D p j
    rw [hx,stable j hj]
  have common : ∀ k, Aperture.PRA.LTh k (Aperture.PRA.S (Aperture.PRA.Rows.width p)) →
      Aperture.PRA.F (Aperture.PRA.Rows.slot k (D.word i)) = Aperture.PRA.F (Aperture.PRA.Rows.slot k (D.word j)) := by
    intro k hk
    have le := Aperture.PRA.lePred hk
    rcases Aperture.PRA.ltOrEq le with lt|eq
    · exact sharedFromPrefix p _ _ hpi hpj k lt
    · rwa [eq]
  have hslots := (receiptPrefixUnique I (D.word i) (D.word j) (Aperture.PRA.lit q)
    (Aperture.PRA.S (Aperture.PRA.Rows.width p)) (D.live i) (D.live j) (ext _ hi) (ext _ hmj) common).2
  have hr : r = Aperture.PRA.Rows.slot (Aperture.PRA.Rows.width p) (D.word j) :=
    hslots _ (Aperture.PRA.leR _)
  refine ⟨?_,?_⟩
  · rw [snocWidth]
    exact (praLeBridge _ _).mp (ext _ hmj)
  · intro k hk
    rw [snocWidth,praSucc] at hk
    rcases Aperture.PRA.ltOrEq ((praLeBridge _ _).mpr (le_of_lt_s hk)) with lt|eq
    · rw [snocSlot _ _ lt]
      exact hpj.2 k ((praLtBridge _ _).mp lt)
    · rw [eq]
      change Aperture.PRA.head (Aperture.PRA.Rows.drop (Aperture.PRA.Rows.width p) (snoc p r)) = _
      rw [snocDrop,Aperture.PRA.headCons]
      exact hr

/-- The extracted branch is an actual internally definable nonempty
pruning set of valid receipt words, not an external sequence of
standard names. The result is uniform in every numerical macro code. -/
theorem internalPruning (I : Interface) (q G : Nat) (h : Chain B.table (beforeCodePR I q) G) :
    ∃ A : Nat, Member B.table .nat (raw (Aperture.PRA.Z : Q B)) A ∧
      ∀ p : Q B, Member B.table .nat (raw p) A →
        ck I p (Aperture.PRA.lit q) ≠ Aperture.PRA.Z ∧
          ∃ r : Q B, receiptEval I (ck I p (Aperture.PRA.lit q)) r ≠ Aperture.PRA.Z ∧
            Member B.table .nat (raw (snoc p r)) A := by
  let D := chainWords I q G h
  obtain ⟨A,hA⟩ := (eventualWitness D).comprehension B.enough
  have conv (p : Q B) : Member B.table .nat (raw p) A ↔ Eventual D p := by
    simpa only [lit_raw] using hA (raw p)
  refine ⟨A,(conv _).mpr ⟨0,fun _ _ => prefixNil _⟩,?_⟩
  intro p hmem
  have hp := (conv p).mp hmem
  have hv := prefixEventualValid D p hp
  obtain ⟨r,hr⟩ := eventualChild D p hp
  refine ⟨hv,r,?_,(conv _).mpr hr⟩
  have hnext := prefixEventualValid D (snoc p r) hr
  rwa [ckAppend I p r _ hv] at hnext

/-- Exact generic same-sort KB bridge: eliminating internally coded
nonempty pruning sets of actual legal receipt words suffices for
literal Stock-style well-foundedness of the padded comparator.
Crucially, neither rank bounds nor any operational calibration enters. -/
theorem internalKB (I : Interface) (q : Nat)
    (noPruning : ¬ ∃ A : Nat, Member B.table .nat (raw (Aperture.PRA.Z : Q B)) A ∧
      ∀ p : Q B, Member B.table .nat (raw p) A →
        ck I p (Aperture.PRA.lit q) ≠ Aperture.PRA.Z ∧
          ∃ r : Q B, receiptEval I (ck I p (Aperture.PRA.lit q)) r ≠ Aperture.PRA.Z ∧
            Member B.table .nat (raw (snoc p r)) A) :
    Terminates B.table (beforeCodePR I q) := by
  by_cases ht : Terminates B.table (beforeCodePR I q)
  · exact ht
  exfalso
  obtain ⟨G,h⟩ := chain.mp ht
  exact noPruning (internalPruning I q G h)

#print axioms eventualChild
#print axioms internalPruning
#print axioms internalKB
end
end NativeLongAsk.FinitePlan.Numeric
