import FiniteOrderAnalysis.HenkinCollapseWellFounded
import FiniteOrderAnalysis.Internal.ApertureDiagramConcatenation
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedTrie
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
noncomputable section
variable {B : Base}

/-- Internally coded extension-first decorated histories. The three
local obligations are exactly that nonempty continuations expose a
valid first alphabet item, actual digit prefixes descend on extending,
and the comparison splits at the first alphabet item. -/
structure Frame (B : Base) where
  valid : Q B→Prop
  validVisible : UnaryVisible B valid
  wordBefore : Q B→Q B→Prop
  wordVisible : BinaryVisible B wordBefore
  emptyTop : ∀ x,¬ wordBefore 0 x
  alphabet : Q B→Prop
  alphabetBefore : Q B→Q B→Prop
  alphabetWF : NoBad B (Restrict alphabet alphabetBefore)
  digit : Q B→Q B→Prop
  digitVisible : BinaryVisible B digit
  digitTotal : ∀ p,∃ d,digit p d
  digitBefore : Q B→Q B→Prop
  digitWF : NoBad B digitBefore
  childBelow : ∀ p a t d e,digit p d→digit (cat p (push a 0)) e→valid (cat p (push a t)) → digitBefore e d
  headValid : ∀ p a t,valid (cat p (push a t))→alphabet a
  consCompare : ∀ a b y x,wordBefore (push a y) (push b x)→
    alphabetBefore a b∨(a=b∧wordBefore y x)

namespace Frame
variable (F : Frame B)
def Cont (p y x : Q B) := F.valid (cat p y)∧F.valid (cat p x)∧F.wordBefore y x
theorem contVisible : TernaryVisible B F.Cont := fun h p y x=>
  Form.conj (F.validVisible h (Term.cat h p y)) (Form.conj (F.validVisible h (Term.cat h p x))
    (F.wordVisible h y x))

theorem continuationWF (p : Q B) : NoBad B (F.Cont p) := by
  intro bad
  let P (d : Q B) := ∃ p,F.digit p d∧Bad B (F.Cont p)
  have pv : UnaryVisible B P := by
    intro Y e d h dt
    apply someQ
    let p:=Term.here B e
    let hr:=h.next .nat
    exact Form.conj (F.digitVisible hr p dt.old) (badVisible F.contVisible hr p)
  obtain ⟨d,hd⟩:=F.digitTotal p
  obtain ⟨d,⟨p,hd,bad⟩,min⟩ := minimal F.digitWF pv ⟨d,p,hd,bad⟩
  have child (a : Q B) : NoBad B (F.Cont (cat p (push a 0))) := by
    intro h
    obtain ⟨e,he⟩:=F.digitTotal (cat p (push a 0))
    have orig := h
    obtain ⟨A,⟨x,hx⟩,step⟩:=h
    obtain ⟨y,hy,_,hxV,_⟩ := step x hx
    have hv : F.valid (cat p (push a x)) := by
      rwa [cat_assoc,cat_push,cat_zero] at hxV
    exact min e ⟨cat p (push a 0),he,orig⟩ (F.childBelow _ _ _ _ _ hd he hv)
  obtain ⟨A,⟨x,hx⟩,step⟩:=bad
  obtain ⟨y,hy,yv,_,yx⟩:=step x hx
  have yn : y≠0 := fun e=>F.emptyTop _ (e ▸ yx)
  let S (w : Q B) := Mem B A w∧w≠0
  have sv : UnaryVisible B S := fun h w=>Form.conj (memVisible A h w) (same w (Term.fixed h 0)).neg
  obtain ⟨D,hD⟩ := (unaryPredicate sv).comprehension B.enough
  have cv (w : Q B) : Mem B D w↔S w := by simpa only [Mem,lit_raw] using hD (raw w)
  have wf := dependentLexMapNoBad (u:=head) (v:=tail) (fun _ t=>t.head) (fun _ t=>t.tail)
    F.alphabetWF child
  apply wf
  refine ⟨D,⟨y,(cv _).mpr ⟨hy,yn⟩⟩,?_⟩
  intro w hw
  obtain ⟨wa,wn⟩ := (cv w).mp hw
  obtain ⟨v,va,vv,wv,vw⟩ := step w wa
  have vn : v≠0 := fun e=>F.emptyTop _ (e ▸ vw)
  refine ⟨v,(cv _).mpr ⟨va,vn⟩,?_⟩
  rcases word v with e|⟨a,t,rfl⟩
  · exact (vn e).elim
  rcases word w with e|⟨b,u,rfl⟩
  · exact (wn e).elim
  simp only [head_push,tail_push]
  rcases F.consCompare _ _ _ _ vw with h|⟨e,h⟩
  · exact .inl ⟨F.headValid p a t vv,F.headValid p b u wv,h⟩
  · subst b
    exact .inr ⟨rfl,by
      unfold Cont
      rw [cat_assoc,cat_assoc,cat_push,cat_zero,cat_push,cat_zero]
      exact ⟨vv,wv,h⟩⟩

theorem wellFounded : NoBad B (Restrict F.valid F.wordBefore) := by
  have h:=F.continuationWF 0
  exact NoBad.mono h (fun _ _ h=>by simpa only [Cont,Restrict,cat_zero] using h)

#print axioms continuationWF
#print axioms wellFounded
end Frame
end
end FiniteOrderAnalysis.HenkinDecoratedTrie

