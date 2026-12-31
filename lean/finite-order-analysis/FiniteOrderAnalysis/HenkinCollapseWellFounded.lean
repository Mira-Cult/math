import FiniteOrderAnalysis.HenkinLeastRows
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCollapseWellFounded
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinLeastRows
noncomputable section
variable {B : Base}

def Restrict (P : Q B→Prop) (r : Q B→Q B→Prop) (y x : Q B) : Prop := P y ∧ P x ∧ r y x

theorem restrictVisible {P : Q B→Prop} {r : Q B→Q B→Prop}
    (v : UnaryVisible B P) (w : BinaryVisible B r) : BinaryVisible B (Restrict P r) := by
  intro Y a x y h tx ty
  exact Form.conj (v h tx) (Form.conj (v h ty) (w h tx ty))

theorem leastNoBad {M : Q B→Prop} {r : Q B→Q B→Prop} :
    NoBad B (Restrict (Least B M r) r) := by
  rintro ⟨A,⟨t,ht⟩,step⟩
  obtain ⟨s,hs,hsW,htW,hst⟩ := step t ht
  have prog : ∀ x,M x→(∀ y,M y→r y x→¬ Mem B A y)→¬ Mem B A x := by
    intro x mx ih hx
    obtain ⟨z,hz,hzW,_,hzx⟩ := step x hx
    exact ih z hzW.1 hzx hz
  exact leastInduction (fun h t=>(memVisible A h t).neg) prog htW ht

theorem leastInitial {M : Q B→Prop} {r : Q B→Q B→Prop}
    (m : UnaryVisible B M) (v : BinaryVisible B r)
    {x y : Q B} (hx : Least B M r x) (hy : M y) (h : r y x) :
    Least B M r y := by
  let W := Least B M r
  let P (a : Q B) := W a ∧ ∀ b, M b→r b a→W b
  have vis : UnaryVisible B P := by
    intro Y e a hr ta
    apply Form.conj (leastVis m v hr ta)
    apply allQ
    let b := Term.here B e
    let hr' := hr.next .nat
    exact Form.arr (m hr' b) (Form.arr (v hr' b ta.old) (leastVis m v hr' b))
  have prog : ∀ a,M a→(∀ b,M b→r b a→P b)→P a := by
    intro a ma ih
    exact ⟨leastClosed ma (fun b mb hb=>(ih b mb hb).1),fun b mb hb=>(ih b mb hb).1⟩
  exact (leastInduction vis prog hx).2 y hy h

def Supports (sup : Q B→Q B→Prop) (P : Q B→Prop) (t : Q B) : Prop :=
  ∀ r,sup r t→P r

theorem supportsVisible {sup : Q B→Q B→Prop} {P : Q B→Prop}
    (v : BinaryVisible B sup) (w : UnaryVisible B P) : UnaryVisible B (Supports sup P) := by
  intro Y a t h tt
  apply allQ
  exact Form.arr (v (h.next .nat) (Term.here B a) tt.old) (w (h.next .nat) (Term.here B a))

/-- Hypotheses for the ordinary, one-index, finite-support BH comparison
on a literal term carrier. Argument labels are represented by their
enclosing term codes. The preservation hypothesis concerns only the
argument order over a source-visible well-ordered support domain. -/
structure OrdinaryFrame (B : Base) where
  legal : Q B→Prop
  legalVisible : UnaryVisible B legal
  before : Q B→Q B→Prop
  beforeVisible : BinaryVisible B before
  argBefore : Q B→Q B→Prop
  argVisible : BinaryVisible B argBefore
  support : Q B→Q B→Prop
  supportVisible : BinaryVisible B support
  subWF : NoBad B support
  trans : ∀ a b c,before a b→before b c→before a c
  sublegal : ∀ s t,legal t→support s t→legal s
  subbefore : ∀ s t,legal t→support s t→before s t
  compareCases : ∀ s t,legal s→legal t→before s t→
    argBefore s t ∨ ∃ r,support r t ∧ (s=r ∨ before s r)
  preserve : ∀ P : Q B→Prop,UnaryVisible B P→NoBad B (Restrict P before)→
    NoBad B (Restrict (fun t=>legal t ∧ Supports support P t) argBefore)

namespace OrdinaryFrame
variable (F : OrdinaryFrame B)

abbrev W := Least B F.legal F.before
abbrev M (t : Q B) := F.legal t ∧ Supports F.support F.W t
theorem wVisible : UnaryVisible B F.W := leastVis F.legalVisible F.beforeVisible
theorem mVisible : UnaryVisible B F.M := fun h t=>
  Form.conj (F.legalVisible h t) (supportsVisible F.supportVisible F.wVisible h t)
theorem mNoBad : NoBad B (Restrict F.M F.argBefore) :=
  F.preserve F.W F.wVisible leastNoBad

theorem allM : ∀ t,F.M t→F.W t := by
  intro t ht
  apply Classical.byContradiction
  intro hn
  let Bad (x : Q B) := F.M x ∧ ¬ F.W x
  have bv : UnaryVisible B Bad := fun h t=>Form.conj (F.mVisible h t) (F.wVisible h t).neg
  obtain ⟨a,ha,min⟩ := minimal F.mNoBad bv ⟨t,ht,hn⟩
  have prior (s : Q B) (hs : F.M s) (h : F.argBefore s a) : F.W s :=
    Classical.byContradiction fun hn=>min s ⟨hs,hn⟩ ⟨hs,ha.1,h⟩
  have pred : ∀ s,F.legal s→F.before s a→F.W s := by
    intro s hs hsa
    apply Classical.byContradiction
    intro hn
    let BadSub (x : Q B) := F.legal x ∧ F.before x a ∧ ¬F.W x
    have sv : UnaryVisible B BadSub := fun h x=>Form.conj (F.legalVisible h x)
      (Form.conj (F.beforeVisible h x (Term.fixed h a)) (F.wVisible h x).neg)
    obtain ⟨b,hb,bmin⟩ := minimal F.subWF sv ⟨s,hs,hsa,hn⟩
    have bM : F.M b := by
      refine ⟨hb.1,?_⟩
      intro r hr
      apply Classical.byContradiction
      intro rn
      exact bmin r ⟨F.sublegal r b hb.1 hr,
        F.trans _ _ _ (F.subbefore r b hb.1 hr) hb.2.1,rn⟩ hr
    apply hb.2.2
    rcases F.compareCases b a hb.1 ha.1.1 hb.2.1 with hl|⟨r,hr,eq|lt⟩
    · exact prior b bM hl
    · exact eq ▸ ha.1.2 r hr
    · exact leastInitial F.legalVisible F.beforeVisible (ha.1.2 r hr) hb.1 lt
  exact ha.2 (leastClosed ha.1.1 pred)

theorem allLegal : ∀ t,F.legal t→F.W t := by
  intro t ht
  apply Classical.byContradiction
  intro hn
  have v : UnaryVisible B (fun s=>F.legal s∧¬F.W s) := fun h t=>
    Form.conj (F.legalVisible h t) (F.wVisible h t).neg
  obtain ⟨a,ha,min⟩ := minimal (P:=fun s=>F.legal s∧¬F.W s) F.subWF v ⟨t,ht,hn⟩
  apply ha.2
  apply F.allM
  refine ⟨ha.1,?_⟩
  intro r hr
  apply Classical.byContradiction
  intro rn
  exact min r ⟨F.sublegal r a ha.1 hr,rn⟩ hr

theorem wellFounded : NoBad B (Restrict F.legal F.before) :=
  NoBad.mono leastNoBad (fun _ _ h=>⟨F.allLegal _ h.1,F.allLegal _ h.2.1,h.2.2⟩)
#print axioms leastNoBad
#print axioms allLegal
#print axioms wellFounded
end OrdinaryFrame
end
end FiniteOrderAnalysis.HenkinCollapseWellFounded

