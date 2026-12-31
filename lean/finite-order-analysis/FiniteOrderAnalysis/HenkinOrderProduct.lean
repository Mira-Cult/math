import FiniteOrderAnalysis.HenkinNumericRecursion
import FiniteOrderAnalysis.Internal.ApertureDiagramCodeLink

set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinOrderProduct
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section

variable {B : Base}

def UnaryVisible (B : Base) (P : Q B→Prop) :=
  ∀ {Y : Type} {a : Y→Assign.Map} {x : Y→Q B}, Rich a → Term a x →
    Form B.table a (fun y=>P (x y))

theorem unaryPredicate {P : Q B→Prop} (h : UnaryVisible B P) : Predicate B P :=
  h (root.next _) (Term.here B base)

def below (p : PR 2) (y x : Q B) : Prop := two p y x=S 0

theorem belowSeen (p : PR 2) : BinaryVisible B (below p) := by
  intro Y a y x h u v
  exact same (Term.two p u v) (Term.fixed h (S 0))

/-- Least numerical choice on a definable nonempty subset; the relation
used for leastness is the internal natural order, not the candidate
proof-theoretic order. -/
def choiceRel (p : PR 2) (P : Q B→Prop) (x y : Q B) : Prop :=
  (P x ∧ P y ∧ below p y x ∧ ∀ z, z<y → ¬(P z ∧ below p z x)) ∨
  (¬P x ∧ y=x)

theorem choiceSeen (p : PR 2) {P : Q B→Prop} (hP : UnaryVisible B P) :
    BinaryVisible B (choiceRel p P) := by
  intro Y a x y h u v
  refine Form.disj (Form.conj (hP h u) (Form.conj (hP h v)
    (Form.conj (belowSeen p h v u) ?_))) (Form.conj (hP h u).neg (same v u))
  apply allQ
  have rich := h.next .nat
  have z := Term.here B a
  exact Form.arr (seenLt z (Term.old (s:=.nat) v))
    (Form.conj (hP rich z) (belowSeen p rich z (Term.old (s:=.nat) u))).neg

theorem choiceTotal (p : PR 2) {P : Q B→Prop} (hP : UnaryVisible B P)
    (nonmin : ∀ x, P x → ∃ y, P y ∧ below p y x) :
    ∀ x, ∃ y, choiceRel p P x y := by
  intro x
  by_cases h : P x
  · have visible : Predicate B (fun y=>P y ∧ below p y x) := Form.conj
      (hP (root.next _) (Term.here B base))
      (belowSeen p (root.next _) (Term.here B base) (Term.fixed (root.next _) x))
    obtain ⟨y,⟨py,lt⟩,least⟩ := leastQ visible (nonmin x h)
    exact ⟨y,Or.inl ⟨h,py,lt,least⟩⟩
  · exact ⟨x,Or.inr ⟨h,rfl⟩⟩

theorem choiceDet (p : PR 2) (P : Q B→Prop) :
    ∀ x y z, choiceRel p P x y → choiceRel p P x z → y=z := by
  intro x y z h h'
  rcases h with ⟨px,py,byx,hy⟩|⟨nx,eq⟩ <;>
    rcases h' with ⟨px',pz,bz,hz⟩|⟨nx',eq'⟩
  · rcases Numerics.trichotomy y z with lt|eq|gt
    · exact (hz _ lt ⟨py,byx⟩).elim
    · exact eq
    · exact (hy _ gt ⟨pz,bz⟩).elim
  · exact (nx' px).elim
  · exact (nx px').elim
  · exact eq.trans eq'.symm

/-- Internal WO gives a minimal element of every definable nonempty
predicate on model numbers, with no internal linearity assumption.
A counterexample admits deterministic numeric least-witness descent
because numericalRecursion realizes the full internal sequence. -/
theorem internalMinimal (p : PR 2) (hp : Terminates B.table p)
    {P : Q B→Prop} (hP : UnaryVisible B P) (nonempty : ∃ x,P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬below p y x := by
  apply Classical.byContradiction
  intro no
  have nonmin : ∀ x, P x → ∃ y,P y ∧ below p y x := by
    intro x hx
    apply Classical.byContradiction
    intro bad
    exact no ⟨x,hx,fun y hy hlt=>bad ⟨y,hy,hlt⟩⟩
  obtain ⟨start,hs⟩ := nonempty
  obtain ⟨G,single,zero,step⟩ := numericalRecursion (choiceSeen p hP) start
    (choiceTotal p hP nonmin) (choiceDet p P)
  let V (i : Q B) := ∀ x, VGraph B G i x → P x
  have seen : Predicate B V := by
    apply allQ
    have h := (root.next .nat).next .nat
    exact Form.arr (graphSeen (h .real G) (Term.here B base).old (Term.here B _))
      (hP h (Term.here B _))
  have inv : ∀ i, V i := by
    apply inductionQ seen
    · intro x hx
      have e := single.2 _ _ _ hx zero
      exact e.symm ▸ hs
    · intro i ih y hy
      obtain ⟨x,hx⟩ := single.1 i
      rcases step i x y hx hy with q|q
      · exact q.2.1
      · exact (q.1 (ih x hx)).elim
  apply (chain.mpr ⟨G,(singleV_iff G).mp single,?_⟩) hp
  intro i x y hx hy
  apply (relation_iff B _ _ _).mpr
  have x' := (graphLit G i x).mpr hx
  have y' : VGraph B G (S (lit B i)) (lit B y) := by
    rw [←lit_next]
    exact (graphLit G i.succ y).mpr hy
  rcases step (lit B i) (lit B x) (lit B y) x' y' with q|q
  · exact q.2.2.1
  · exact (q.1 (inv _ _ x')).elim

/-- Product whose Numerics.first coordinate chooses the component and whose
Numerics.second coordinate chooses a position within it. The canonical source
pairing can differ from a host pairing while determining the identical
ordinal sum. -/
def productCode (p q : PR 2) : PR 2 :=
  let ay := Aperture.Code.one Aperture.Code.first (.proj 0)
  let ax := Aperture.Code.one Aperture.Code.first (.proj 1)
  let byy := Aperture.Code.one Aperture.Code.second (.proj 0)
  let bxx := Aperture.Code.one Aperture.Code.second (.proj 1)
  Aperture.Code.eqIf ay ax (Aperture.Code.two q byy bxx) (Aperture.Code.two p ay ax)

theorem productAt (p q : PR 2) (y x : Q B) :
    two (productCode p q) y x =
      if Numerics.first y=Numerics.first x then two q (Numerics.second y) (Numerics.second x) else two p (Numerics.first y) (Numerics.first x) := by
  unfold two productCode Numerics.first Numerics.second
  simp only [eqIf,evTwo,evOne,evProj]
  rfl

def projected (B : Base) (G : Nat) (guard : Q B→Prop) (p : PR 1) (z : Q B) :=
  ∃ i x, VGraph B G i x ∧ guard x ∧ one p x=z

theorem projectedVisible (G : Nat) {guard : Q B→Prop} (hg : UnaryVisible B guard)
    (p : PR 1) : UnaryVisible B (projected B G guard p) := by
  intro Y a z rich v
  apply someQ
  apply someQ
  have h := (rich.next .nat).next .nat
  have i := Term.old (s:=.nat) (Term.here B a)
  have x := Term.here B (ext .nat a)
  exact Form.conj (graphSeen (h .real G) i x)
    (Form.conj (hg h x) (same (Term.one p x) (Term.old (s:=.nat) (Term.old (s:=.nat) v))))

theorem trueVisible (B : Base) : UnaryVisible B (fun _=>True) :=
  fun _ u=>(same u u).iffOf (fun _=>by simp)

theorem firstFiberVisible (a : Q B) : UnaryVisible B (fun x=>Numerics.first x=a) :=
  fun h u=>same (Term.one Aperture.Code.first u) (Term.fixed h a)

theorem productTerminates (B : Base) (p q : PR 2)
    (hp : Terminates B.table p) (hq : Terminates B.table q) :
    Terminates B.table (productCode p q) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,hG⟩ := chain.mp bad
  have single := (singleV_iff (B:=B) G).mpr hG.1
  obtain ⟨x,hx⟩ := single.1 0
  let P := projected B G (fun _=>True) Aperture.Code.first
  obtain ⟨a,ha,minA⟩ := internalMinimal p hp
    (projectedVisible G (trueVisible B) Aperture.Code.first)
    (show ∃ a,P a from ⟨Numerics.first x,0,x,hx,trivial,rfl⟩)
  let P' := projected B G (fun x=>Numerics.first x=a) Aperture.Code.second
  obtain ⟨i,t,ht,_,firstEq⟩ := ha
  obtain ⟨b,hb,minB⟩ := internalMinimal q hq
    (projectedVisible G (firstFiberVisible a) Aperture.Code.second)
    (show ∃ b,P' b from ⟨Numerics.second t,i,t,ht,firstEq,rfl⟩)
  obtain ⟨j,v,hv,firstEq',secondEq⟩ := hb
  have hv' := (graphRaw G j v).mp hv
  obtain ⟨w,hw⟩ := hG.1.1 (raw j).succ
  have next := (relation_iff B _ _ _).mp (hG.2 (raw j) (raw v) w hv' hw)
  change Numerics.second v=b at secondEq
  rw [productAt,lit_raw,firstEq',secondEq] at next
  have hw' := (graphLit G (raw j).succ w).mpr hw
  have anyA : P (Numerics.first (lit B w)) :=
    ⟨lit B (raw j).succ,lit B w,hw',trivial,rfl⟩
  by_cases sameA : Numerics.first (lit B w)=a
  · rw [ite_eq_left sameA] at next
    have anyB : P' (Numerics.second (lit B w)) :=
      ⟨lit B (raw j).succ,lit B w,hw',sameA,rfl⟩
    exact minB _ anyB next
  · rw [ite_eq_right sameA] at next
    exact minA _ anyA next

theorem productStock {k : Nat} (hk : 2≤k) (p q : PR 2)
    (hp : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩)
    (hq : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula q)]⟩) :
    ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula (productCode p q))]⟩ :=
  (iffStock _ hk).mpr fun M=>productTerminates ⟨k,hk,M⟩ p q ((iffStock _ hk).mp hp M) ((iffStock _ hk).mp hq M)

theorem productCodeExact (p q : PR 2) (y x : Nat) :
    test (productCode p q) y x =
      if (Aperture.Batch.decode y).1=(Aperture.Batch.decode x).1 then
        test q (Aperture.Batch.decode y).2 (Aperture.Batch.decode x).2
      else test p (Aperture.Batch.decode y).1 (Aperture.Batch.decode x).1 := by
  unfold test productCode
  simp only [Aperture.Code.runEq,Aperture.Code.runTwo,Aperture.Code.runOne,Aperture.Code.runFirst,Aperture.Code.runSecond]
  rfl

#print axioms productStock
#print axioms productCodeExact
#print axioms internalMinimal
end
end FiniteOrderAnalysis.HenkinOrderProduct
