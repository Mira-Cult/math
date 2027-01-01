import OrdinalAnalysisAdaptersAggregate436.Generation
import OrdinalAnalysis.NormalOperators

/-! All-input semantics of the actual finite-kind aggregate. The ordinary
pure evaluator never observes a base-order value. We track one designated
base input by a fresh inert marker through its actual evaluation; at the
empty input that marker erases to the ordinary zero value. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation

/-- This inert existing data shape is distinguished from every ordinary
well-formed ground constructor value: its two operands have no Meaning.
It has no application or specialization rule. -/
def marker : Value := .add .plus .sum

mutual
inductive ParamRel : Value → Value → Prop where
  | refl (a : Value) : ParamRel a a
  | atom : ParamRel .zero marker
  | closure {t : Term} {e p : List Value} : EnvRel e p → ParamRel (.closure t e) (.closure t p)
  | poly {t : Term} {e p : List Value} : EnvRel e p → ParamRel (.poly t e) (.poly t p)
  | plusLeft {a b : Value} : ParamRel a b → ParamRel (.plusLeft a) (.plusLeft b)
  | timesLeft {a b : Value} : ParamRel a b → ParamRel (.timesLeft a) (.timesLeft b)
  | add {a b c d : Value} : ParamRel a c → ParamRel b d → ParamRel (.add a b) (.add c d)
  | product {a b c d : Value} : ParamRel a c → ParamRel b d → ParamRel (.product a b) (.product c d)
  | exp {a b : Value} : ParamRel a b → ParamRel (.exp a) (.exp b)
  | indexed {a b : Value} : ParamRel a b → ParamRel (.indexed a) (.indexed b)
inductive EnvRel : List Value → List Value → Prop where
  | nil : EnvRel [] []
  | cons {a b : Value} {e p : List Value} : ParamRel a b → EnvRel e p → EnvRel (a::e) (b::p)
end

theorem EnvRel.refl (e : List Value) : EnvRel e e := by
  induction e with
  | nil => exact .nil
  | cons x xs ih=>exact .cons (.refl _) ih

theorem EnvRel.lookup {e p : List Value} (h : EnvRel e p) {i : Nat} {v : Value} (hv : e[i]? = some v) :
    ∃ w,p[i]?=some w ∧ ParamRel v w := by
  induction i generalizing e p with
  | zero =>
    cases h with
    | nil => simp at hv
    | cons hr he => simp at hv; subst v; exact ⟨_,rfl,hr⟩
  | succ i ih =>
    cases h with
    | nil => simp at hv
    | cons hr he => exact ih he hv

theorem EnvRel.append {e p e' p' : List Value} (h : EnvRel e p) (h' : EnvRel e' p') : EnvRel (e++e') (p++p') := by
  induction e generalizing p with
  | nil => cases h; exact h'
  | cons a e ih => cases h with | cons hr he=>exact .cons hr (ih he)

inductive TaskRel : Task → Task → Prop where
  | eval {t : Term} {e p : List Value} : EnvRel e p → TaskRel (.eval t e) (.eval t p)
  | app {a b c d : Value} : ParamRel a c → ParamRel b d → TaskRel (.app a b) (.app c d)
  | spec {a b : Value} : ParamRel a b → TaskRel (.spec a) (.spec b)

/-- Actual evaluation transports the inert parameter without inspecting
it; no evaluation or normalization theorem is replaced. -/
theorem Run.paramForward {q q' : Task} {v : Value} (h : Run q v)
    (hm : TaskRel q q') : ∃ w,Run q' w ∧ ParamRel v w := by
  induction h generalizing q' with
  | var hv =>
    cases hm with | eval me =>
      obtain ⟨w,hw,hr⟩ := me.lookup hv
      exact ⟨w,.var hw,hr⟩
  | lam => cases hm with | eval me=>exact ⟨_,.lam _ _ _,.closure me⟩
  | gen => cases hm with | eval me=>exact ⟨_,.gen _ _ _,.poly me⟩
  | app hf ha hc ifn ia ic =>
    cases hm with | eval me=>
      obtain ⟨f',h',r'⟩ := ifn (.eval me)
      obtain ⟨a',ha',ra'⟩ := ia (.eval me)
      obtain ⟨v',hv',rv'⟩ := ic (.app r' ra')
      exact ⟨v',.app h' ha' hv',rv'⟩
  | spec hf hc iff ic =>
    cases hm with | eval me=>
      obtain ⟨f',h',r'⟩ := iff (.eval me)
      obtain ⟨v',hv',rv'⟩ := ic (.spec r')
      exact ⟨v',.spec h' hv',rv'⟩
  | closure hb ih =>
    cases hm with | app rf ra =>
      cases rf with
      | refl =>
        obtain ⟨w,hw,hr⟩ := ih (.eval (EnvRel.cons ra (EnvRel.refl _)))
        exact ⟨w,.closure hw,hr⟩
      | closure he =>
        obtain ⟨w,hw,hr⟩ := ih (.eval (EnvRel.cons ra he))
        exact ⟨w,.closure hw,hr⟩
  | plus a => cases hm with | app rf ra=>cases rf; exact ⟨_,.plus _,.plusLeft ra⟩
  | plusLeft a b =>
    cases hm with | app rf ra=>
      cases rf with
      | refl => exact ⟨_,.plusLeft _ _,.add (.refl _) ra⟩
      | plusLeft h => exact ⟨_,.plusLeft _ _,.add h ra⟩
  | times a => cases hm with | app rf ra=>cases rf; exact ⟨_,.times _,.timesLeft ra⟩
  | timesLeft a b =>
    cases hm with | app rf ra=>
      cases rf with
      | refl => exact ⟨_,.timesLeft _ _,.product (.refl _) ra⟩
      | timesLeft h => exact ⟨_,.timesLeft _ _,.product h ra⟩
  | power a => cases hm with | app rf ra=>cases rf; exact ⟨_,.power _,.exp ra⟩
  | sum a => cases hm with | app rf ra=>cases rf; exact ⟨_,.sum _,.indexed ra⟩
  | poly hb ih =>
    cases hm with | spec rf=>
      cases rf with
      | refl =>
        obtain ⟨w,hw,hr⟩ := ih (.eval (EnvRel.refl _))
        exact ⟨w,.poly hw,hr⟩
      | poly he =>
        obtain ⟨w,hw,hr⟩ := ih (.eval he)
        exact ⟨w,.poly hw,hr⟩

/-- The well-founded constructor shape, exposed by actual pure evaluation
and chosen numerical indexed-sum applications. It is independent of X. -/
inductive Shape where
  | atom | zero | one
  | add (a b : Shape)
  | product (a b : Shape)
  | exp (a : Shape)
  | indexed (f : Nat→Shape)

inductive ShapeMeaning : Value → Shape → Prop where
  | atom : ShapeMeaning marker .atom
  | zero : ShapeMeaning .zero .zero
  | one : ShapeMeaning .one .one
  | add {a b A B} : ShapeMeaning a A → ShapeMeaning b B → ShapeMeaning (.add a b) (.add A B)
  | product {a b A B} : ShapeMeaning a A → ShapeMeaning b B → ShapeMeaning (.product a b) (.product A B)
  | exp {a A} : ShapeMeaning a A → ShapeMeaning (.exp a) (.exp A)
  | indexed {f : Value} {v : Nat→Value} {A : Nat→Shape} :
      (∀ n,Apply f (numeral n) (v n)) → (∀ n,ShapeMeaning (v n) (A n)) → ShapeMeaning (.indexed f) (.indexed A)

universe u

def Shape.order : Shape → RelationalOrder.{u} → RelationalOrder.{u}
  | .atom,X=>X
  | .zero,_=>RelationalOrder.finite 0
  | .one,_=>RelationalOrder.singleton
  | .add a b,X=>RelationalOrder.addition (a.order X) (b.order X)
  | .product a b,X=>RelationalOrder.multiplication (a.order X) (b.order X)
  | .exp a,X=>RelationalOrder.exponentWords (a.order X)
  | .indexed f,X=>RelationalOrder.indexedSum RelationalOrder.natural (fun i=>(f i.down).order X)

/-- Every actual closed-value Meaning transfers to the open symbolic
shape. Evaluating that shape at the empty order recovers the original
order exactly; the original typed proof supplies the induction tree. -/
theorem Meaning.toShape {v w : Value} {A : RelationalOrder.{0}} (h : Meaning v A) (hr : ParamRel v w) :
    ∃ s,ShapeMeaning w s ∧ s.order (RelationalOrder.finite 0)=A := by
  induction h generalizing w with
  | zero => cases hr with
    | refl => exact ⟨.zero,.zero,rfl⟩
    | atom => exact ⟨.atom,.atom,rfl⟩
  | one => cases hr; exact ⟨.one,.one,rfl⟩
  | add ha hb ia ib =>
    cases hr with
    | refl =>
      obtain ⟨x,hx,ex⟩:=ia (.refl _)
      obtain ⟨y,hy,ey⟩:=ib (.refl _)
      exact ⟨.add x y,.add hx hy,by simp only [Shape.order,ex,ey]⟩
    | add ra rb =>
      obtain ⟨x,hx,ex⟩:=ia ra
      obtain ⟨y,hy,ey⟩:=ib rb
      exact ⟨.add x y,.add hx hy,by simp only [Shape.order,ex,ey]⟩
  | product ha hb ia ib =>
    cases hr with
    | refl =>
      obtain ⟨x,hx,ex⟩:=ia (.refl _)
      obtain ⟨y,hy,ey⟩:=ib (.refl _)
      exact ⟨.product x y,.product hx hy,by simp only [Shape.order,ex,ey]⟩
    | product ra rb =>
      obtain ⟨x,hx,ex⟩:=ia ra
      obtain ⟨y,hy,ey⟩:=ib rb
      exact ⟨.product x y,.product hx hy,by simp only [Shape.order,ex,ey]⟩
  | exp ha ia =>
    cases hr with
    | refl => obtain ⟨x,hx,ex⟩:=ia (.refl _); exact ⟨.exp x,.exp hx,by simp only [Shape.order,ex]⟩
    | exp ra => obtain ⟨x,hx,ex⟩:=ia ra; exact ⟨.exp x,.exp hx,by simp only [Shape.order,ex]⟩
  | @indexed f A v ha hm ih =>
    have lift (g : Value) (r : ParamRel f g) : ∃ s,ShapeMeaning (.indexed g) s ∧ s.order (RelationalOrder.finite 0)=RelationalOrder.indexedSum RelationalOrder.natural (fun i=>A i.down) := by
      have hw (n : Nat) := Run.paramForward (ha n) (.app r (.refl _))
      let w (n:Nat) := Classical.choose (hw n)
      have huv (n:Nat) := Classical.choose_spec (hw n)
      let hs (n:Nat) := ih n (huv n).2
      let ss (n:Nat) := Classical.choose (hs n)
      refine ⟨.indexed ss,.indexed (fun n=>(huv n).1) (fun n=>(Classical.choose_spec (hs n)).1),?_⟩
      change RelationalOrder.indexedSum RelationalOrder.natural (fun i=>(ss i.down).order (RelationalOrder.finite 0)) = _
      congr 1
      funext i
      exact (Classical.choose_spec (hs i.down)).2
    cases hr with
    | refl => exact lift _ (.refl _)
    | indexed r => exact lift _ r

end NativeLongAsk.OrderSemantic.OpenAggregate
