import AperturePortSentence

/-! Projection of a genuine internal descending sequence. The flag,
owner and certificate selector can be any PR functions. -/
namespace Aperture.PositivePort
open Z3Source Z3Source.Diagram Bridge Formula Names Names.Mixed Names.Mixed.Numerics
variable {B : Base} {G : Nat} {i x y : NumTm} {n : Nat}

noncomputable def run (p : PR 3) (t y x : Numerics.Q B) :=
  eval B p (addArg t (addArg y (addArg x Fin.elim0)))

def invoke (p : PR 3) (t y x : PR n) : PR n :=
  .comp p (Fin.cases t (Fin.cases y (fun _ => x)))

theorem runInvoke (p : PR 3) (t y x : PR n) (xs : Args B n) :
    eval B (invoke p t y x) xs = run p (eval B t xs) (eval B y xs) (eval B x xs) := by
  rw [invoke,evComp,run]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ l =>
    cases l using Fin.cases with
    | zero => rfl
    | succ v =>
      cases v using Fin.cases with
      | zero => rfl
      | succ z => exact Fin.elim0 z

theorem emptyArgs (B : Base) :
    lit B ∘ (Fin.elim0 : Terms 0) = Fin.elim0 := funext fun j => Fin.elim0 j

theorem successful (p : PR 3) (t y x : NumTm) :
    B.table.truth (accept p t y x) ↔ run p (lit B t) (lit B y) (lit B x) = S 0 := by
  change Graph B.table p (args t y x) (.succ .zero) ↔ _
  rw [Numerics.correct,args,liftArgs,liftArgs,liftArgs,emptyArgs,lit_next,lit_zero,run]

theorem read (p : PR 2) (y x : NumTm) :
    B.table.truth (relation p y x) ↔ two p (lit B y) (lit B x) = S 0 := by
  change Graph B.table p (terms y (terms x Fin.elim0)) (.succ .zero) ↔ _
  rw [Numerics.correct,liftArgs,liftArgs,emptyArgs,lit_next,lit_zero,two]

/-- The flag and witness search are opaque. The candidate must pass the
actual verifier again, so no completeness of either search is needed
in a nonstandard diagram. -/
def port (p : PR 3) (flag owner : PR 1) (w : PR 2) : PR 2 :=
  let l := Code.one flag (.proj 0)
  let r := Code.one flag (.proj 1)
  let yes : PR 2 := Code.inc .zero
  let check := invoke p w (Code.one owner (.proj 0)) (Code.one owner (.proj 1))
  Code.chooseZero r (Code.chooseZero l (Code.ltIf (.proj 0) (.proj 1) yes .zero) .zero)
    (Code.chooseZero l yes (Code.eqIf check yes yes .zero))

open scoped Classical in
theorem portEval (p : PR 3) (flag owner : PR 1) (w : PR 2) (y x : Numerics.Q B) :
    two (port p flag owner w) y x =
      if one flag x = 0 then
        if one flag y = 0 then (if y < x then S 0 else 0) else 0
      else
        if one flag y = 0 then S 0 else
          if run p (two w y x) (one owner y) (one owner x) = S 0 then S 0 else 0 := by
  simp only [two,port,Numerics.choose,Numerics.eqIf,Numerics.ltIf,evOne,evProj,evZero,
    evInc,runInvoke]
  rfl

theorem invalid (p : PR 3) (flag owner : PR 1) (w : PR 2) (y x : Numerics.Q B)
    (d : two (port p flag owner w) y x = S 0) (b : one flag x = 0) :
    one flag y = 0 ∧ y < x := by
  rw [portEval,ite_eq_left b] at d
  split at d
  · split at d
    · exact ⟨by assumption,by assumption⟩
    · exact (S_ne_zero _ d.symm).elim
  · exact (S_ne_zero _ d.symm).elim

theorem live (p : PR 3) (flag owner : PR 1) (w : PR 2) (y x : Numerics.Q B)
    (d : two (port p flag owner w) y x = S 0)
    (hy : one flag y ≠ 0) (hx : one flag x ≠ 0) :
    run p (two w y x) (one owner y) (one owner x) = S 0 := by
  rw [portEval,ite_eq_right hx,ite_eq_right hy] at d
  split at d
  · assumption
  · exact (S_ne_zero _ d.symm).elim

end Aperture.PositivePort

namespace Aperture.PositivePort
open Z3Source Z3Source.Diagram Bridge Names Names.Mixed Names.Mixed.Numerics
variable {B : Base} {G : Nat} {i x y : NumTm}

def projected (B : Base) (G : Nat) (owner : PR 1) (i y : NumTm) :=
  ∃ x : NumTm, B.table.truth (record G i x) ∧ one owner (lit B x) = lit B y

theorem records (B : Base) (G : Nat) : Uniform B.table .nat (fun i x => B.table.truth (record G i x)) := by
  intro Y a i x h u v
  exact Form.mem B.table (s := .nat) B.enough (Atom.pair u v) (h .real G)

theorem projectedForm (B : Base) (G : Nat) (owner : PR 1) :
    Uniform B.table .nat (projected B G owner) := by
  intro Y a i z h u v
  refine Form.some (s := .nat) (F := fun x y =>
    B.table.truth (record G (i y) x) ∧ one owner (lit B x) = lit B (z y)) B.low ?_
  exact Form.conj (records B G (h.next .nat) u.old (.fresh _ _))
    (Numerics.same (Term.one owner (Term.here B _)) (Term.atom v.old))

theorem fiber (B : Base) (G : Nat) (i y : NumTm) :
    B.table.truth (record G i y) ↔ Fiber B.table .nat G i y := by
  refine ⟨fun h => ⟨tag i y,Equal.refl B.enough _,h⟩,?_⟩
  rintro ⟨t,e,w⟩
  exact Member.change (s := .nat) (x := t) (y := tag i y) B.enough e w

theorem project (B : Base) (G : Nat) (owner : PR 1) (g : Single B.table G) :
    ∃ H, Single B.table H ∧ ∀ i y, B.table.truth (record H i y) ↔ projected B G owner i y := by
  obtain ⟨H,h,_⟩ := Uniform.graph (s := .nat) (M := B.table) (R := projected B G owner) (projectedForm B G owner) B.enough B.enough
  have r : ∀ i y, B.table.truth (record H i y) ↔ projected B G owner i y :=
    fun i y => (fiber B H i y).trans (h i y)
  refine ⟨H,⟨?_,?_⟩,r⟩
  · intro i
    obtain ⟨x,d⟩ := g.1 i
    refine ⟨raw (one owner (lit B x)),(r _ _).mpr ⟨x,d,(lit_raw _).symm⟩⟩
  · rintro i y z ⟨f,t⟩
    obtain ⟨x,u,e⟩ := (r _ _).mp f
    obtain ⟨w,l,b⟩ := (r _ _).mp t
    exact lit_eq.mp (e.symm.trans ((congrArg (one owner) (lit_eq.mpr (g.2 i x w ⟨u,l⟩))).trans b))

def SafeAt (B : Base) (G : Nat) (flag : PR 1) (z : Numerics.Q B) :=
  ∀ i x, B.table.truth (record G i x) → one flag (lit B x) = 0 → ¬ lit B x < z

theorem safeForm (B : Base) (G : Nat) (flag : PR 1) : Predicate B (SafeAt B G flag) := by
  refine Form.every (a := ext .nat base) (s := .nat) (F := fun i z => ∀ x,
    B.table.truth (record G i x) → one flag (lit B x) = 0 → ¬ lit B x < lit B z.1) B.low ?_
  refine Form.every (a := ext .nat (ext .nat base)) (s := .nat) (F := fun x z =>
    B.table.truth (record G z.1 x) → one flag (lit B x) = 0 → ¬ lit B x < lit B z.2.1) B.low ?_
  have h := ((Mixed.root.next .nat).next .nat).next .nat
  exact Form.arr (records B G h (.old (.fresh _ _)) (.fresh _ _))
    (.arr (Numerics.same (Term.one flag (Term.here B _)) (Term.fixed h 0))
      (seenLt (Term.here B _) ((Term.here B _).old.old)).neg)

theorem flags (B : Base) (G : Nat) (p : PR 3) (flag owner : PR 1) (w : PR 2)
    (c : Chain B.table (port p flag owner w) G) (i x : NumTm)
    (h : B.table.truth (record G i x)) : one flag (lit B x) ≠ 0 := by
  have a : ∀ z, SafeAt B G flag z := by
    apply inductionQ (P := SafeAt B G flag) (safeForm _ _ _)
    · exact fun _ _ _ _ => no_lt_zero _
    intro z pre r b hb bad l
    obtain ⟨u,hu⟩ := c.1.1 r.succ
    have e := (read (B := B) _ _ _).mp (c.2 r b u hb hu)
    have f := invalid p flag owner w _ _ e bad
    exact pre r.succ u hu f.1 (le_trans f.2 (s_cancel l))
  exact fun hbad => a (S (lit B x)) i x h hbad (le_refl _)

theorem transport (B : Base) (p : PR 3) (flag owner : PR 1) (w : PR 2)
    (s : Stops B.table p) : Terminates B.table (port p flag owner w) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨G,c⟩ := chain.mp n
  obtain ⟨H,t,h⟩ := project B G owner c.1
  obtain ⟨i,x,y,u,v,e⟩ := s H t
  obtain ⟨a,f,a'⟩ := (h _ _).mp u
  obtain ⟨b,l,b'⟩ := (h _ _).mp v
  have d := (read (B := B) _ _ _).mp (c.2 i a b f l)
  have j := live p flag owner w _ _ d (flags _ _ _ _ _ _ c _ _ l) (flags _ _ _ _ _ _ c _ _ f)
  apply e
  refine ⟨raw (two w (lit B b) (lit B a)),(successful (B := B) p _ _ _).mpr ?_⟩
  rw [lit_raw,←a',←b']
  exact j

theorem recode {k : Nat} (g : 2 ≤ k) (p : PR 3) (flag owner : PR 1) (w : PR 2)
    (s : Checked k p) :
    ∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[WO (Formula.formula (port p flag owner w))]⟩ :=
  (iffStock _ g).mpr (fun M => transport ⟨k,g,M⟩ p flag owner w ((checkedIff p g).mp s M))

end Aperture.PositivePort
