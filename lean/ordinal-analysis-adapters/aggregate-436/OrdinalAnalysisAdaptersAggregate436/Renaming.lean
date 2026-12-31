import OrdinalAnalysisAdaptersAggregate436.Evaluator

/-! A syntactic environment-relabelling relation for the actual pure
operator evaluator. Type annotations are ignored by the evaluator, and
additional unused environment fields do not change observations. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

inductive TermMatch : (Nat → Nat) → Term → Term → Prop where
  | var {r : Nat→Nat} (i : Nat) : TermMatch r (.var i) (.var (r i))
  | lam {r : Nat→Nat} {a a' : Ty} {b b' : Term} :
      TermMatch (upRen r) b b' → TermMatch r (.lam a b) (.lam a' b')
  | app {r : Nat→Nat} {f f' a a' : Term} :
      TermMatch r f f' → TermMatch r a a' → TermMatch r (.app f a) (.app f' a')
  | gen {r : Nat→Nat} {k k' : Kind} {b b' : Term} :
      TermMatch r b b' → TermMatch r (.gen k b) (.gen k' b')
  | spec {r : Nat→Nat} {a a' : Ty} {f f' : Term} :
      TermMatch r f f' → TermMatch r (.spec f a) (.spec f' a')
  | ask {r : Nat→Nat} {f f' : Term} : TermMatch r f f' → TermMatch r (.ask f) (.ask f')

theorem TermMatch.self (t : Term) : TermMatch id t t := by
  induction t with
  | var => exact .var _
  | lam _ _ ih =>
    apply TermMatch.lam
    have e : upRen id = id := by funext i; cases i <;> rfl
    simpa [e] using ih
  | app _ _ iff ia => exact .app iff ia
  | gen _ _ ih => exact .gen ih
  | spec _ _ ih => exact .spec ih
  | ask _ ih => exact .ask ih

theorem TermMatch.ren (t : Term) (r : Nat→Nat) : TermMatch r t (t.ren r) := by
  induction t generalizing r with
  | var => exact .var _
  | lam _ _ ih => exact .lam (ih (upRen r))
  | app _ _ iff ia => exact .app (iff r) (ia r)
  | gen _ _ ih => exact .gen (ih r)
  | spec _ _ ih => exact .spec (ih r)
  | ask _ ih => exact .ask (ih r)

theorem TermMatch.tyRen (t : Term) (r : Nat→Nat) : TermMatch id t (t.tyRen r) := by
  induction t generalizing r with
  | var => exact .var _
  | lam _ _ ih =>
    apply TermMatch.lam
    have e : upRen id = id := by funext i; cases i <;> rfl
    simpa [e] using ih r
  | app _ _ iff ia => exact .app (iff r) (ia r)
  | gen _ _ ih => exact .gen (ih (upRen r))
  | spec _ _ ih => exact .spec (ih r)
  | ask _ ih => exact .ask (ih r)

/-- A computable presentation may keep different unused closure
environment entries. This relation explicitly retains lookup
correspondence for every actually renamed index, including absence. -/
inductive RenVal : Value → Value → Prop where
  | refl (v : Value) : RenVal v v
  | closure {b c : Term} {e p : List Value} {r : Nat→Nat}
      (w : Nat → Value) :
      TermMatch (upRen r) b c →
      (∀ i, e[i]? = none ↔ p[r i]? = none) →
      (∀ i v, e[i]? = some v → p[r i]? = some (w i)) →
      (∀ i v, e[i]? = some v → RenVal v (w i)) →
      RenVal (.closure b e) (.closure c p)
  | poly {b c : Term} {e p : List Value} {r : Nat→Nat}
      (w : Nat → Value) :
      TermMatch r b c →
      (∀ i, e[i]? = none ↔ p[r i]? = none) →
      (∀ i v, e[i]? = some v → p[r i]? = some (w i)) →
      (∀ i v, e[i]? = some v → RenVal v (w i)) →
      RenVal (.poly b e) (.poly c p)
  | plusLeft {a b : Value} : RenVal a b → RenVal (.plusLeft a) (.plusLeft b)
  | timesLeft {a b : Value} : RenVal a b → RenVal (.timesLeft a) (.timesLeft b)
  | add {a b c d : Value} : RenVal a c → RenVal b d → RenVal (.add a b) (.add c d)
  | product {a b c d : Value} : RenVal a c → RenVal b d → RenVal (.product a b) (.product c d)
  | exp {a b : Value} : RenVal a b → RenVal (.exp a) (.exp b)
  | indexed {f g : Value} : RenVal f g → RenVal (.indexed f) (.indexed g)

structure EnvMatch (r : Nat→Nat) (e p : List Value) : Prop where
  absent : ∀ i, e[i]? = none ↔ p[r i]? = none
  present : ∀ i v, e[i]? = some v → ∃ w, p[r i]? = some w ∧ RenVal v w

theorem EnvMatch.refl (e : List Value) : EnvMatch id e e :=
  ⟨fun _=>Iff.rfl,fun _ v h=>⟨v,h,.refl _⟩⟩

theorem EnvMatch.cons {r : Nat→Nat} {e p : List Value} {a b : Value}
    (h : EnvMatch r e p) (hr : RenVal a b) :
    EnvMatch (upRen r) (a::e) (b::p) := by
  constructor
  · intro i
    cases i with
    | zero => simp [upRen]
    | succ i => exact h.absent i
  · intro i v hv
    cases i with
    | zero =>
      simp at hv
      subst v
      exact ⟨b,rfl,hr⟩
    | succ i => exact h.present i v hv

noncomputable def EnvMatch.select {r : Nat→Nat} {e p : List Value} (h : EnvMatch r e p) (i : Nat) : Value :=
  match eq : e[i]? with
  | none => .zero
  | some v => Classical.choose (h.present i v eq)

theorem EnvMatch.selectLookup {r : Nat→Nat} {e p : List Value} (h : EnvMatch r e p)
    {i : Nat} {v : Value} (hv : e[i]?=some v) :
    p[r i]? = some (h.select i) := by
  unfold EnvMatch.select
  split
  next eq => simp [hv] at eq
  next w eq =>
    have e := Option.some.inj (eq.symm.trans hv)
    subst w
    exact (Classical.choose_spec (h.present i v eq)).1

theorem EnvMatch.selectRelated {r : Nat→Nat} {e p : List Value} (h : EnvMatch r e p)
    {i : Nat} {v : Value} (hv : e[i]?=some v) :
    RenVal v (h.select i) := by
  unfold EnvMatch.select
  split
  next eq => simp [hv] at eq
  next w eq =>
    have e := Option.some.inj (eq.symm.trans hv)
    subst w
    exact (Classical.choose_spec (h.present i v eq)).2

theorem EnvMatch.closure {r : Nat→Nat} {e p : List Value} {b c : Term}
    (h : EnvMatch r e p) (hm : TermMatch (upRen r) b c) :
    RenVal (.closure b e) (.closure c p) :=
  .closure h.select hm h.absent (fun _ _ hv=>h.selectLookup hv) (fun _ _ hv=>h.selectRelated hv)

theorem EnvMatch.poly {r : Nat→Nat} {e p : List Value} {b c : Term}
    (h : EnvMatch r e p) (hm : TermMatch r b c) :
    RenVal (.poly b e) (.poly c p) :=
  .poly h.select hm h.absent (fun _ _ hv=>h.selectLookup hv) (fun _ _ hv=>h.selectRelated hv)

inductive TaskMatch : Task → Task → Prop where
  | eval {r : Nat→Nat} {t u : Term} {e p : List Value} :
      TermMatch r t u → EnvMatch r e p → TaskMatch (.eval t e) (.eval u p)
  | app {f g a b : Value} : RenVal f g → RenVal a b → TaskMatch (.app f a) (.app g b)
  | spec {f g : Value} : RenVal f g → TaskMatch (.spec f) (.spec g)

theorem lookupBack {r : Nat→Nat} {e p : List Value} (h : EnvMatch r e p)
    {i : Nat} {w : Value} (hw : p[r i]? = some w) :
    ∃ v, e[i]? = some v ∧ RenVal v w := by
  cases e' : e[i]? with
  | none => have bad := (h.absent i).mp e'; simp [hw] at bad
  | some v =>
    obtain ⟨w',hw',hr⟩ := h.present i v e'
    have eq := Option.some.inj (hw'.symm.trans hw)
    subst w'
    exact ⟨v,rfl,hr⟩

theorem Run.forward {q q' : Task} {v : Value} (h : Run q v)
    (hm : TaskMatch q q') : ∃ w, Run q' w ∧ RenVal v w := by
  induction h generalizing q' with
  | var hv =>
    cases hm with
    | eval mt me =>
      cases mt
      obtain ⟨w,hw,hr⟩ := me.present _ _ hv
      exact ⟨w,.var hw,hr⟩
  | lam a b e =>
    cases hm with
    | eval mt me =>
      cases mt with
      | lam hbody => exact ⟨_,.lam _ _ _,me.closure hbody⟩
  | gen k b e =>
    cases hm with
    | eval mt me =>
      cases mt with
      | gen hbody => exact ⟨_,.gen _ _ _,me.poly hbody⟩
  | app hf ha hc ifn ia ic =>
    cases hm with
    | eval mt me =>
      cases mt with
      | app mf ma =>
        obtain ⟨f',h',r'⟩ := ifn (.eval mf me)
        obtain ⟨a',ha',ra'⟩ := ia (.eval ma me)
        obtain ⟨v',hv',rv'⟩ := ic (.app r' ra')
        exact ⟨v',.app h' ha' hv',rv'⟩
  | spec hf hc iff ic =>
    cases hm with
    | eval mt me =>
      cases mt with
      | spec mf =>
        obtain ⟨f',h',r'⟩ := iff (.eval mf me)
        obtain ⟨v',hv',rv'⟩ := ic (.spec r')
        exact ⟨v',.spec h' hv',rv'⟩
  | closure hb ih =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl =>
        have he : upRen id = id := by funext i; cases i <;> rfl
        obtain ⟨w,hw,hr⟩ := ih (.eval (TermMatch.self _) (he ▸ (EnvMatch.refl _).cons ra))
        exact ⟨w,.closure hw,hr⟩
      | closure w mt hn hw hr =>
        have me : EnvMatch _ _ _ := ⟨hn,fun i v hv=>⟨w i,hw i v hv,hr i v hv⟩⟩
        obtain ⟨w,hw,hr⟩ := ih (.eval mt (me.cons ra))
        exact ⟨w,.closure hw,hr⟩
  | plus a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.plus _,.plusLeft ra⟩
  | plusLeft a b =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl => exact ⟨_,.plusLeft _ _,.add (.refl _) ra⟩
      | plusLeft hr => exact ⟨_,.plusLeft _ _,.add hr ra⟩
  | times a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.times _,.timesLeft ra⟩
  | timesLeft a b =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl => exact ⟨_,.timesLeft _ _,.product (.refl _) ra⟩
      | timesLeft hr => exact ⟨_,.timesLeft _ _,.product hr ra⟩
  | power a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.power _,.exp ra⟩
  | sum a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.sum _,.indexed ra⟩
  | poly hb ih =>
    cases hm with
    | spec rf =>
      cases rf with
      | refl =>
        obtain ⟨w,hw,hr⟩ := ih (.eval (TermMatch.self _) (EnvMatch.refl _))
        exact ⟨w,.poly hw,hr⟩
      | poly w mt hn hw hr =>
        have me : EnvMatch _ _ _ := ⟨hn,fun i v hv=>⟨w i,hw i v hv,hr i v hv⟩⟩
        obtain ⟨w,hw,hr⟩ := ih (.eval mt me)
        exact ⟨w,.poly hw,hr⟩
theorem Run.backward {q q' : Task} {v : Value} (h : Run q' v)
    (hm : TaskMatch q q') : ∃ w, Run q w ∧ RenVal w v := by
  induction h generalizing q with
  | var hv =>
    cases hm with
    | eval mt me =>
      cases mt
      obtain ⟨w,hw,hr⟩ := lookupBack me hv
      exact ⟨w,.var hw,hr⟩
  | lam a b e =>
    cases hm with
    | eval mt me =>
      cases mt with
      | lam hbody => exact ⟨_,.lam _ _ _,me.closure hbody⟩
  | gen k b e =>
    cases hm with
    | eval mt me =>
      cases mt with
      | gen hbody => exact ⟨_,.gen _ _ _,me.poly hbody⟩
  | app hf ha hc ifn ia ic =>
    cases hm with
    | eval mt me =>
      cases mt with
      | app mf ma =>
        obtain ⟨f',h',r'⟩ := ifn (.eval mf me)
        obtain ⟨a',ha',ra'⟩ := ia (.eval ma me)
        obtain ⟨v',hv',rv'⟩ := ic (.app r' ra')
        exact ⟨v',.app h' ha' hv',rv'⟩
  | spec hf hc iff ic =>
    cases hm with
    | eval mt me =>
      cases mt with
      | spec mf =>
        obtain ⟨f',h',r'⟩ := iff (.eval mf me)
        obtain ⟨v',hv',rv'⟩ := ic (.spec r')
        exact ⟨v',.spec h' hv',rv'⟩
  | closure hb ih =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl =>
        have he : upRen id = id := by funext i; cases i <;> rfl
        obtain ⟨w,hw,hr⟩ := ih (.eval (TermMatch.self _) (he ▸ (EnvMatch.refl _).cons ra))
        exact ⟨w,.closure hw,hr⟩
      | closure w mt hn hw hr =>
        have me : EnvMatch _ _ _ := ⟨hn,fun i v hv=>⟨w i,hw i v hv,hr i v hv⟩⟩
        obtain ⟨w,hw,hr⟩ := ih (.eval mt (me.cons ra))
        exact ⟨w,.closure hw,hr⟩
  | plus a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.plus _,.plusLeft ra⟩
  | plusLeft a b =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl => exact ⟨_,.plusLeft _ _,.add (.refl _) ra⟩
      | plusLeft hr => exact ⟨_,.plusLeft _ _,.add hr ra⟩
  | times a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.times _,.timesLeft ra⟩
  | timesLeft a b =>
    cases hm with
    | app rf ra =>
      cases rf with
      | refl => exact ⟨_,.timesLeft _ _,.product (.refl _) ra⟩
      | timesLeft hr => exact ⟨_,.timesLeft _ _,.product hr ra⟩
  | power a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.power _,.exp ra⟩
  | sum a =>
    cases hm with
    | app rf ra =>
      cases rf
      exact ⟨_,.sum _,.indexed ra⟩
  | poly hb ih =>
    cases hm with
    | spec rf =>
      cases rf with
      | refl =>
        obtain ⟨w,hw,hr⟩ := ih (.eval (TermMatch.self _) (EnvMatch.refl _))
        exact ⟨w,.poly hw,hr⟩
      | poly w mt hn hw hr =>
        have me : EnvMatch _ _ _ := ⟨hn,fun i v hv=>⟨w i,hw i v hv,hr i v hv⟩⟩
        obtain ⟨w,hw,hr⟩ := ih (.eval mt me)
        exact ⟨w,.poly hw,hr⟩
theorem Meaning.forward {v w : Value} {A : RelationalOrder.{0}}
    (h : Meaning v A) (hr : RenVal v w) : Meaning w A := by
  induction h generalizing w with
  | zero => cases hr; exact .zero
  | one => cases hr; exact .one
  | add ha hb ia ib =>
    cases hr with
    | refl => exact .add ha hb
    | add ra rb => exact .add (ia ra) (ib rb)
  | product ha hb ia ib =>
    cases hr with
    | refl => exact .product ha hb
    | product ra rb => exact .product (ia ra) (ib rb)
  | exp ha ia =>
    cases hr with
    | refl => exact .exp ha
    | exp ra => exact .exp (ia ra)
  | indexed happ hm ih =>
    cases hr with
    | refl => exact .indexed happ hm
    | indexed rf =>
      have hstep := fun n => Run.forward (happ n) (.app rf (.refl _))
      exact .indexed (fun n => (Classical.choose_spec (hstep n)).1)
        (fun n => ih n (Classical.choose_spec (hstep n)).2)

theorem Meaning.backward {v w : Value} {A : RelationalOrder.{0}}
    (h : Meaning v A) (hr : RenVal w v) : Meaning w A := by
  induction h generalizing w with
  | zero => cases hr; exact .zero
  | one => cases hr; exact .one
  | add ha hb ia ib =>
    cases hr with
    | refl => exact .add ha hb
    | add ra rb => exact .add (ia ra) (ib rb)
  | product ha hb ia ib =>
    cases hr with
    | refl => exact .product ha hb
    | product ra rb => exact .product (ia ra) (ib rb)
  | exp ha ia =>
    cases hr with
    | refl => exact .exp ha
    | exp ra => exact .exp (ia ra)
  | indexed happ hm ih =>
    cases hr with
    | refl => exact .indexed happ hm
    | indexed rf =>
      have hstep := fun n => Run.backward (happ n) (.app rf (.refl _))
      exact .indexed (fun n => (Classical.choose_spec (hstep n)).1)
        (fun n => ih n (Classical.choose_spec (hstep n)).2)

#print axioms Run.forward
#print axioms Run.backward
#print axioms Meaning.forward
#print axioms Meaning.backward
end NativeLongAsk.OrderSemantic
