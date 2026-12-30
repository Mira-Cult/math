import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaStencils
import OriginalSeedRecoder.Transport.OmegaAgeMem
import OriginalSeedRecoder.Transport.SourceWiresQuote
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

/-! A compositional stencil carries two shape judgements and an
action guarded by the endpoint heights. The *test* contains no
quantification over proof objects or possible replies. -/

def Span (v d w z a b : M) :=
  valid a ∧ valid b ∧ (height a ≤ₚ d → height b ≤ₚ d → Wire v d w z a b)

open BoolCode (both either lt)

def spanN (v d w z a b : M) :=
  both (mobileN O a) (both (mobileN O b)
    (either (lt d (height a)) (either (lt d (height b)) (wireN v d w z a b))))

declare_model_quote qspanN for spanN [a, b, c, d, e, x] at v


theorem beyond {p : Prop} {a b : M} : (b <ₚ a ∨ p) ↔ (a ≤ₚ b → p) := by
  constructor
  · intro l h;exact l.resolve_left (fun r => notLT b (leTrans r h))
  · intro q;rcases leOrLt a b with h|h
    · exact .inr (q h)
    · exact .inl h

theorem spanIff : spanN v d w z a b = O ↔ Span v d w z a b := by
  simp only [spanN,Span,valid,mobile,BoolCode.both_iff,BoolCode.either_iff,BoolCode.lt_iff,
    wireIff,beyond]

omit [Model M] in
theorem Span.use (h : Span v d w z a b) (k : height a ≤ₚ d) (l : height b ≤ₚ d) :
    Wire v d w z a b := h.2.2 k l

theorem Span.finish (h : Span v d w Z a b) (k : height a ≤ₚ d) (l : height b ≤ₚ d) :
    Wired nativeB v d w a b := (h.use k l).out

theorem Span.blank (h : mobile z a) : Span v d blankN z (ageShift z a) a :=
  ⟨mobileValid (Plain.ageMobile h _),mobileValid h,fun _ k => wireBlank h k⟩
theorem Span.rigid (p : M) : Span v d blankN z (Expr.rigid p) (Expr.rigid p) := by
  have h : Span v d blankN z (ageShift z (Expr.rigid p)) (Expr.rigid p) :=
    Span.blank (mobileRigid ..)
  rwa [ageRigid] at h
theorem Span.number (i : M) : Span v d blankN z (numeral i) (numeral i) := by
  have h : Span v d blankN z (ageShift z (numeral i)) (numeral i) :=
    Span.blank (mAny (Plain.mNum _) _)
  rwa [Plain.ageNumeral] at h

theorem below {p : M} (h : S p ≤ₚ d) : p ≤ₚ d := leTrans (leStep _) h
theorem arrowLim (h : height (arrow a b) ≤ₚ d) : height a ≤ₚ d ∧ height b ≤ₚ d := by
  rw [heightArrow] at h
  exact supLe.mp (below h)

theorem Span.wk (p : Span v d w z a x) : Span v d w z (Expr.wk a) (Expr.wk x) := by
  refine ⟨vWk p.1,vWk p.2.1,?_⟩
  rw [hWk p.1,hWk p.2.1]
  exact fun h k => (p.use h k).wk

theorem Span.dep (p : Span v d w z a x) (q : Span v d u z b y) :
    Span v d (arrN w u) z (arrow a b) (arrow x y) := by
  refine ⟨vArrow p.1 q.1,vArrow p.2.1 q.2.1,?_⟩
  intro m n
  exact wireArrow (p.use (arrowLim m).1 (arrowLim n).1) (q.use (arrowLim m).2 (arrowLim n).2) m n

theorem Span.arr (p : Span v d w z a x) (q : Span v d u z b y) :
    Span v d (arrN w u) z (View.arr a b) (View.arr x y) := p.wk.dep q.wk

theorem Span.neg (p : Span v d w z a x) :
    Span v d (noWire w) z (View.neg a) (View.neg x) := p.arr (Span.rigid _)
theorem Span.dbl (p : Span v d w z a x) :
    Span v d (dblWN w) z (double a) (double x) := p.neg.neg
theorem Span.conj (p : Span v d w z a x) (q : Span v d u z b y) :
    Span v d (andWN w u) z (View.conj a b) (View.conj x y) := (p.arr q.neg).neg
theorem Span.disj (p : Span v d w z a x) (q : Span v d u z b y) :
    Span v d (orWN w u) z (View.disj a b) (View.disj x y) := p.neg.arr q.dbl
theorem Span.iffW (p : Span v d w z a x) (q : Span v d u z b y) :
    Span v d (bothWN w u) z (equiv a b) (equiv x y) := (p.arr q).conj (q.arr p)

theorem Span.box (p : Span v d w (S z) a x) :
    Span v d (boxN w) z (uni a) (uni x) := by
  refine ⟨vUni p.1,vUni p.2.1,?_⟩
  intro m n
  refine wireBox (p.use ?_ ?_) m n
  · rw [heightUni] at m;exact below m
  · rw [heightUni] at n;exact below n
theorem Span.quant (p : Span v d w (more s z) a x) :
    Span v d (quantWN s w) z (View.quant s a) (View.quant s x) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [moreZero] at p
    rw [quantWN,condZ,quantZero,quantZero];exact (Span.number _).dep p
  · rw [moreSucc] at p
    rw [quantWN,condS,quantSucc,quantSucc];exact p.box

#print axioms spanIff
#print axioms Span.finish
#print axioms Span.iffW
#print axioms Span.quant
end Aperture.PRA.Finite.View
