import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinClockParameter
import FiniteOrderAnalysis.Internal.ApertureGlassRecognition
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

/-- Pull back source well-foundedness along a source-visible numerical map. -/
theorem pullbackNoBad {r : Q B→Q B→Prop} (h : NoBad B r) {f : Q B→Q B} (fv : VisibleMap B f) :
    NoBad B (fun y x=>r (f y) (f x)) := by
  rintro ⟨A,⟨z,hz⟩,steps⟩
  obtain ⟨a,⟨x,hx,_,rfl⟩,hm⟩:=minimal h (mapImageVisible A (trueVisible B) fv)
    (show ∃ a,mapImage B A (fun _=>True) f a from ⟨f z,z,hz,trivial,rfl⟩)
  obtain ⟨y,hy,hyx⟩:=steps x hx
  exact hm (f y) ⟨y,hy,trivial,rfl⟩ hyx

theorem wideBoardNoBad (g : Nat) (bound : g+3≤B.level) : NoBad B (below (Aperture.Graded.Wide.program g)) := by
  let p:=FiniteOrderAnalysis.TaggedPresentations.widePresent g B.level bound
  have h : ∃ q : Pf,infer (Ctx.empty B.level) q=some ⟨[],[WO (formula (Aperture.Graded.Wide.program g))]⟩ :=
    ⟨p.proof,p.checked⟩
  exact terminatesNoBad _ ((iffStock _ B.enough).mp h B.table)

theorem widePrefixLive (g : Nat) (d u w : Q B)
    (h : Glass.valid g (push d (cat u w))) : Glass.valid g (push d u) := by
  rw [Glass.valid_at] at h ⊢
  intro e
  apply h
  rw [finish_cat,e,finish_failed]

theorem wideChildLower (g : Nat) (d u a t : Q B)
    (h : Glass.valid g (push d (cat u (push a t)))) :
    Glass.less g (push d (cat u (push a 0))) (push d u) := by
  have h1:=widePrefixLive g d u _ h
  have h2:Glass.valid g (push d (cat u (push a 0))) := by
    apply widePrefixLive g d _ t
    simpa [cat_assoc] using h
  apply (Glass.less_valid h2 h1).mpr
  rw [lex_push,ite_eq_left rfl]
  have e:= (lex_cat u (push a 0) 0).mpr (lex_push_zero a 0)
  simpa only [cat_nil] using e

def widePolicy (g : Nat) (d : Q B) (bound : g+3≤B.level) : DigitPolicy B where
  accepted:=fun w=>Glass.valid g (push d w)
  acceptedVisible:=fun hr t=>Glass.seenValid g hr ((Term.fixed hr d).push t)
  before:=fun y x=>Glass.less g (push d y) (push d x)
  wf:=pullbackNoBad (wideBoardNoBad g bound) (fun hr t=>(Term.fixed hr d).push t)
  childLower:=wideChildLower g d

theorem widePolicyVisible (g : Nat) {Y : Type} {e : Y→Assign.Map} {d w : Y→Q B}
    (hr : Rich e) (dt : Term e d) (wt : Term e w) :
    Form B.table e (fun y=>Glass.valid g (push (d y) (w y))) :=
  Glass.seenValid g hr (dt.push wt)

#print axioms widePolicy
#print axioms wideChildLower
end
end FiniteOrderAnalysis.HenkinDecoratedWords

