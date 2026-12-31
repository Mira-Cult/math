import FiniteOrderAnalysis.Internal.ApertureDiagramExact
import FiniteOrderAnalysis.Internal.ApertureDiagramCodeLink
import FiniteOrderAnalysis.Internal.ApertureDiagramFiber
import FiniteOrderAnalysis.Internal.ApertureDiagramSegments
open scoped Classical

/-! Arithmetic closure of the literal represented well-order sentence.
All graph transformations below are definable in the *same* Henkin
diagram; no standardness assumption on its numerical parameters. -/
namespace FiniteOrderAnalysis.HenkinOrderClosure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
noncomputable section

variable {B : Base}

theorem leastQ {P : Q B → Prop} (hp : Predicate B P) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  obtain ⟨A,hA⟩ := Test.comprehension (s:=.nat) B.enough hp
  apply Classical.byContradiction
  intro no
  let F (x : Q B) := ∀ y, y < x → ¬ P y
  have hv : Predicate B F := by
    apply allQ
    have hmem := Form.mem B.table (s:=.nat) B.enough (.fresh .nat (ext .nat base))
      ((Atom.fixed (.set .nat) A).old.old)
    exact Form.arr (seenLt (Term.here B _) (Term.here B base).old)
      ((hmem.iffOf (fun z => hA z.1)).neg)
  have hf (x : Q B) : F x := by
    apply inductionQ hv
    · exact fun y h => (no_lt_zero y h).elim
    · intro x ih y hy hyP
      rcases Numerics.trichotomy y x with e|he|e
      · exact ih y e hyP
      · exact no ⟨x,he ▸ hyP,ih⟩
      · exact Numerics.not_lt (le_of_lt_s hy) e
  obtain ⟨x,hx⟩ := h
  exact hf (S x) x (Numerics.le_refl _) hx

theorem recForm (B : Base) (G : Nat) :
    Uniform B.table .nat (fun i x => B.table.truth (record G i x)) := by
  intro Y a i x h u v
  exact Form.mem B.table (s := .nat) B.enough (Atom.pair u v) (h .real G)

theorem moveTime {G : Nat} {i j x : NumTm} (e : Equal B.table i j)
    (u : B.table.truth (record G i x)) : B.table.truth (record G j x) := by
  have t : Test B.table .nat (fun n => B.table.truth (record G n x)) :=
    recForm B G (root.next .nat) (.fresh _ _) (.old (.fixed .nat x))
  exact Test.subst (P := fun n => B.table.truth (record G n x)) B.low t e u

def occurs (B : Base) (G : Nat) (p : PR 1) (z : Q B) : Prop :=
  ∃ i x : NumTm, B.table.truth (record G i x) ∧ one p (lit B x) = z

theorem occursSeen (B : Base) (G : Nat) (p : PR 1) : Predicate B (occurs B G p) := by
  unfold Predicate occurs
  refine Form.some (a:=ext .nat base) (s:=.nat) (F:=fun i z => ∃ x : NumTm,
      B.table.truth (record G i x) ∧ one p (lit B x) = lit B z.1) B.low ?_
  refine Form.some (a:=ext .nat (ext .nat base)) (s:=.nat) (F:=fun x z =>
      B.table.truth (record G z.1 x) ∧ one p (lit B x) = lit B z.2.1) B.low ?_
  exact Form.conj (recForm B G ((root.next .nat).next .nat |>.next .nat)
    (Atom.fresh .nat (ext .nat base) |>.old) (.fresh _ _))
    (same (Term.one p (Term.here B _)) (Term.here B base).old.old)

theorem minimum (B : Base) (G : Nat) (p : PR 1) (h : Single B.table G) :
    ∃ (a : Q B) (i x : NumTm), B.table.truth (record G i x) ∧ one p (lit B x) = a ∧
      ∀ j y, B.table.truth (record G j y) → ¬ one p (lit B y) < a := by
  obtain ⟨x,hx⟩ := h.1 .zero
  obtain ⟨a,⟨i,t,ht,he⟩,hmin⟩ := leastQ (occursSeen B G p) ⟨_,.zero,x,hx,rfl⟩
  exact ⟨a,i,t,ht,he,fun j y hy hlt => hmin _ hlt ⟨j,y,hy,rfl⟩⟩

/-- A definable image of a shifted sequence, using an arbitrary fixed
unary PR map on its values. -/
def mappedTail (B : Base) (G : Nat) (p : PR 1) (b i v : NumTm) :=
  ∃ x, B.table.truth (record G (.add b i) x) ∧ one p (lit B x) = lit B v

theorem mappedTailForm (B : Base) (G : Nat) (p : PR 1) (b : NumTm) :
    Uniform B.table .nat (mappedTail B G p b) := by
  intro Y a i z h u v
  refine Form.some (s:=.nat) (F:=fun x y =>
    B.table.truth (record G (.add b (i y)) x) ∧ one p (lit B x) = lit B (z y)) B.low ?_
  exact Form.conj (recForm B G (h.next .nat) (Atom.add (h .nat b) u).old (.fresh _ _))
    (same (Term.one p (Term.here B _)) (Term.atom v.old))

theorem projectTail (B : Base) (G : Nat) (p : PR 1) (b : NumTm)
    (g : Single B.table G) :
    ∃ H, Single B.table H ∧ ∀ i y, B.table.truth (record H i y) ↔ mappedTail B G p b i y := by
  obtain ⟨H,h,_⟩ := Uniform.graph (s:=.nat) (M:=B.table)
    (R:=mappedTail B G p b) (mappedTailForm B G p b) B.enough B.enough
  have r : ∀ i y, B.table.truth (record H i y) ↔ mappedTail B G p b i y := by
    intro i y
    rw [← h i y]
    refine ⟨fun t => ⟨tag i y,Equal.refl B.enough _,t⟩,?_⟩
    rintro ⟨t,e,w⟩
    exact Member.change (s:=.nat) (x:=t) (y:=tag i y) B.enough e w
  refine ⟨H,⟨?_,?_⟩,r⟩
  · intro i
    obtain ⟨x,u⟩ := g.1 (.add b i)
    exact ⟨raw (one p (lit B x)),(r _ _).mpr ⟨x,u,(lit_raw _).symm⟩⟩
  · rintro i y z ⟨f,t⟩
    obtain ⟨x,u,e⟩ := (r _ _).mp f
    obtain ⟨w,l,a⟩ := (r _ _).mp t
    exact lit_eq.mp (e.symm.trans ((congrArg (one p)
      (lit_eq.mpr (g.2 _ x w ⟨u,l⟩))).trans a))

/-- Keep the selected part in its original order, and put its
complement first in ordinary numerical order. The selector can be
any numerical PR predicate (nonzero means selected). -/
def paddedCut (p : PR 2) (q : PR 1) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  Aperture.Code.chooseZero (Aperture.Code.one q y)
    (Aperture.Code.chooseZero (Aperture.Code.one q x)
      (Aperture.Code.ltIf y x (Aperture.Code.inc .zero) .zero) (Aperture.Code.inc .zero))
    (Aperture.Code.chooseZero (Aperture.Code.one q x) .zero p)

theorem paddedCutExact (p : PR 2) (q : PR 1) (y x : Nat) :
    test (paddedCut p q) y x =
      if Aperture.Code.unary q y = 0 then
        if Aperture.Code.unary q x = 0 then (if y<x then 1 else 0) else 1
      else if Aperture.Code.unary q x = 0 then 0 else test p y x := by
  unfold test paddedCut
  simp only [Aperture.Code.runChoose,Aperture.Code.runOne,Aperture.Code.runLt,Aperture.Code.runInc]
  rfl

theorem paddedCutModel (B : Base) (p : PR 2) (q : PR 1) (y x : Q B) :
    two (paddedCut p q) y x =
      if one q y = 0 then
        if one q x = 0 then (if y<x then S 0 else 0) else S 0
      else if one q x = 0 then 0 else two p y x := by
  unfold two paddedCut
  simp only [choose,evOne,evProj,ltIf,evInc,evZero]
  rfl

theorem cutTerminates (B : Base) (p : PR 2) (q : PR 1)
    (hp : Terminates B.table p) : Terminates B.table (paddedCut p q) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,chainG⟩ := chain.mp bad
  let P (z : Q B) := occurs B G (.proj 0) z ∧ one q z = 0
  have hP : Predicate B P := Form.conj (occursSeen B G _)
    (same (Term.one q (Term.here B _)) (Term.fixed (root.next _) 0))
  by_cases h : ∃ a, P a
  · obtain ⟨a,⟨⟨i,x,hx,he⟩,hq⟩,hmin⟩ := leastQ hP h
    have ex : lit B x = a := by simpa only [evProj1] using he
    obtain ⟨y,hy⟩ := chainG.1.1 i.succ
    have hv := (relation_iff B _ _ _).mp (chainG.2 i x y hx hy)
    rw [paddedCutModel,ex,hq] at hv
    by_cases hqy : one q (lit B y) = 0
    · rw [ite_eq_left hqy] at hv
      by_cases hlt : lit B y < a
      · exact hmin _ hlt ⟨⟨i.succ,y,hy,by simp [evProj1]⟩,hqy⟩
      · simp only [ite_eq_right hlt] at hv
        exact S_ne_zero _ hv.symm
    · rw [ite_eq_right hqy,ite_eq_left rfl] at hv
      exact S_ne_zero _ hv.symm
  · apply (chain.mpr ⟨G,chainG.1,?_⟩) hp
    intro i x y hx hy
    have nx : one q (lit B x) ≠ 0 := fun e =>
      h ⟨_,⟨i,x,hx,by simp [evProj1]⟩,e⟩
    have ny : one q (lit B y) ≠ 0 := fun e =>
      h ⟨_,⟨i.succ,y,hy,by simp [evProj1]⟩,e⟩
    have hv := (relation_iff B _ _ _).mp (chainG.2 i x y hx hy)
    rw [paddedCutModel,ite_eq_right ny,ite_eq_right nx] at hv
    exact (relation_iff B _ _ _).mpr hv

theorem cutStock {k : Nat} (hk : 2≤k) (p : PR 2) (q : PR 1)
    (hp : ∃ f : Pf, infer (Ctx.empty k) f = some ⟨[],[WO (formula p)]⟩) :
    ∃ f : Pf, infer (Ctx.empty k) f = some ⟨[],[WO (formula (paddedCut p q))]⟩ :=
  (iffStock _ hk).mpr fun M => cutTerminates ⟨k,hk,M⟩ p q ((iffStock _ hk).mp hp M)


/-- Exact interval membership for the conventional padded cut
[a,b) of an all-natural numerical comparison (no linearity assumed
for the same-sort closure proof itself). -/
def intervalSelector (p : PR 2) (z a : Nat) : PR 1 :=
  let cmp (n : Nat) := Aperture.Code.two p (.proj 0) (Aperture.Code.constant n)
  Aperture.Code.eqIf (cmp z) (Aperture.Code.constant 1) .zero
    (Aperture.Code.eqIf (cmp a) (Aperture.Code.constant 1) (Aperture.Code.constant 1) .zero)

theorem intervalSelectorExact (p : PR 2) (z a y : Nat) :
    Aperture.Code.unary (intervalSelector p z a) y =
      if test p y z ≠ 1 ∧ test p y a = 1 then 1 else 0 := by
  unfold intervalSelector
  simp only [Aperture.Code.ifEq,Aperture.Code.constEq,Aperture.Code.applyTwo,
    Aperture.Code.varEq]
  by_cases h : test p y z = 1
  · simp only [h,ite_true]; rfl
  · by_cases h' : test p y a = 1 <;> simp [h,h'] <;> rfl

def imageRel (p : PR 2) (f : PR 1) : PR 2 :=
  Aperture.Code.two p (Aperture.Code.one f (.proj 0)) (Aperture.Code.one f (.proj 1))

theorem imageRelModel (B : Base) (p : PR 2) (f : PR 1) (y x : Q B) :
    two (imageRel p f) y x = two p (one f y) (one f x) := by
  unfold two imageRel
  rw [evTwo,evOne,evOne,evProj,evProj]
  rfl

theorem imageRelExact (p : PR 2) (f : PR 1) (y x : Nat) :
    test (imageRel p f) y x = test p (Aperture.Code.unary f y) (Aperture.Code.unary f x) := by
  unfold test imageRel
  rw [Aperture.Code.runTwo,Aperture.Code.runOne,Aperture.Code.runOne]
  rfl

/-- One finite written comparator per key, with a written fallback.
Unlike a dynamic unbounded theory lookup, no internal key selects
anything outside the finite external roster of supplied proofs. -/
def dispatch (key item : PR 1) (base : PR 2) : List (Nat × PR 2) → PR 2
  | [] => imageRel base item
  | (j,p)::ps =>
    Aperture.Code.eqIf (Aperture.Code.one key (.proj 1)) (Aperture.Code.constant j)
      (imageRel p item) (dispatch key item base ps)

def taggedSum (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) : PR 2 :=
  Aperture.Code.ltIf (Aperture.Code.one key (.proj 0)) (Aperture.Code.one key (.proj 1))
    (Aperture.Code.inc .zero)
    (Aperture.Code.eqIf (Aperture.Code.one key (.proj 0)) (Aperture.Code.one key (.proj 1))
      (dispatch key item base ps) .zero)

theorem dispatchModel (B : Base) (key item : PR 1) (base p : PR 2)
    (j : Nat) (ps : List (Nat × PR 2)) (x y : Q B) :
    two (dispatch key item base ((j,p)::ps)) y x =
      if one key x = numeral B j then two p (one item y) (one item x)
      else two (dispatch key item base ps) y x := by
  rw [dispatch]
  unfold two
  rw [eqIf,evOne,evProj,evConst]
  change (if one key x = numeral B j then two (imageRel p item) y x
    else two (dispatch key item base ps) y x) = _
  rw [imageRelModel]
  rfl

theorem chooseDispatch (B : Base) (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2))
    (a : Q B) :
    ∃ p, (p=base ∨ p∈ps.map Prod.snd) ∧ ∀ x y, one key x = a →
      two (dispatch key item base ps) y x = two p (one item y) (one item x) := by
  induction ps with
  | nil => exact ⟨base,.inl rfl,fun x y _ => imageRelModel _ _ _ _ _⟩
  | cons q ps ih =>
    by_cases h : a = numeral B q.1
    · exact ⟨q.2,.inr (by simp),fun x y e => by rw [dispatchModel,e,ite_eq_left h]⟩
    · obtain ⟨p,hp,he⟩ := ih
      exact ⟨p,hp.imp id (fun e=>List.mem_cons_of_mem _ e),fun x y e => by
        rw [dispatchModel,e,ite_eq_right h,he _ _ e]⟩

theorem taggedSumModel (B : Base) (key item : PR 1) (base : PR 2)
    (ps : List (Nat × PR 2)) (y x : Q B) :
    two (taggedSum key item base ps) y x =
      if one key y < one key x then S 0
      else if one key y = one key x then two (dispatch key item base ps) y x else 0 := by
  unfold two taggedSum
  simp only [ltIf,eqIf,evOne,evProj,evInc,evZero]
  rfl

theorem taggedSumPeel (B : Base) (key item : PR 1) (base : PR 2)
    (ps : List (Nat × PR 2)) {x y : Q B}
    (h : two (taggedSum key item base ps) y x = S 0)
    (h' : ¬one key y < one key x) :
    one key y = one key x ∧ two (dispatch key item base ps) y x = S 0 := by
  rw [taggedSumModel,ite_eq_right h'] at h
  by_cases e : one key y = one key x
  · exact ⟨e,by simpa only [ite_eq_left e] using h⟩
  · rw [ite_eq_right e] at h
    exact (S_ne_zero _ h.symm).elim

def allAt (B : Base) (G : Nat) (key : PR 1) (b : NumTm) (a : Q B) (i : NumTm) :=
  ∀ x, B.table.truth (record G (.add b i) x) → one key (lit B x) = a

theorem allAtSeen (B : Base) (G : Nat) (key : PR 1) (b : NumTm) (a : Q B) :
    Test B.table .nat (allAt B G key b a) := by
  refine Form.every (a:=ext .nat base) (s:=.nat) (F:=fun x z =>
    B.table.truth (record G (.add b z.1) x) → one key (lit B x) = a) B.low ?_
  have h := (root.next .nat).next .nat
  exact Form.arr (recForm B G h (Atom.add (h .nat b) (.old (.fresh _ _))) (.fresh _ _))
    (same (Term.one key (Term.here B _)) (Term.fixed h _))

theorem stayAtMinimum (B : Base) (G : Nat) (key item : PR 1) (base : PR 2)
    (ps : List (Nat × PR 2)) (c : Chain B.table (taggedSum key item base ps) G)
    (b t : NumTm) (w : B.table.truth (record G b t)) (a : Q B) (e : one key (lit B t)=a)
    (l : ∀ k y, B.table.truth (record G k y) → ¬one key (lit B y)<a) :
    ∀ i, allAt B G key b a i := by
  apply Test.induct B.enough (allAtSeen B G key b a)
  · intro x p
    have u := moveTime (B:=B) (addZero _ B.enough b) p
    exact (congrArg (one key) (lit_eq.mpr (c.1.2 b _ _ ⟨u,w⟩))).trans e
  · intro i ih y q
    have r := moveTime (B:=B) (addNext _ B.enough b i) q
    obtain ⟨x,p⟩ := c.1.1 (.add b i)
    have v := (relation_iff B _ _ _).mp (c.2 _ _ _ p r)
    exact (taggedSumPeel _ _ _ _ _ v (by rw [ih x p]; exact l _ _ r)).1.trans (ih x p)

theorem taggedSumTerminates (B : Base) (key item : PR 1) (base : PR 2)
    (ps : List (Nat × PR 2))
    (h : ∀ p, (p=base ∨ p∈ps.map Prod.snd) → Terminates B.table p) :
    Terminates B.table (taggedSum key item base ps) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  obtain ⟨a,b,t,w,e,l⟩ := minimum B G key c.1
  have fixed := stayAtMinimum B G key item base ps c b t w a e l
  obtain ⟨p,hp,hselect⟩ := chooseDispatch B key item base ps a
  obtain ⟨H,hH,hr⟩ := projectTail B G item b c.1
  apply (chain.mpr ⟨H,hH,?_⟩) (h p hp)
  intro i x y hx hy
  obtain ⟨v,hv,ev⟩ := (hr _ _).mp hx
  obtain ⟨u,hu,eu⟩ := (hr _ _).mp hy
  have hcomp := (relation_iff B _ _ _).mp
    (c.2 _ _ _ hv (moveTime (B:=B) (addNext _ B.enough b i) hu))
  have hn : ¬one key (lit B u) < one key (lit B v) := by
    rw [fixed _ _ hu,fixed _ _ hv]
    exact Numerics.irreflexive _
  have hcomp' := (taggedSumPeel B key item base ps hcomp hn).2
  rw [hselect _ _ (fixed _ _ hv)] at hcomp'
  apply (relation_iff B _ _ _).mpr
  rw [← eu,← ev]
  exact hcomp'

theorem taggedSumStock {k : Nat} (hk : 2≤k) (key item : PR 1) (base : PR 2)
    (ps : List (Nat × PR 2))
    (h : ∀ p, (p=base ∨ p∈ps.map Prod.snd) →
      ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩) :
    ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula (taggedSum key item base ps))]⟩ :=
  (iffStock _ hk).mpr fun M => taggedSumTerminates ⟨k,hk,M⟩ key item base ps
    (fun p hp => (iffStock _ hk).mp (h p hp) M)

#print axioms intervalSelectorExact
#print axioms taggedSumStock
#print axioms cutStock

end
#print axioms leastQ
#print axioms minimum
#print axioms projectTail
end FiniteOrderAnalysis.HenkinOrderClosure
